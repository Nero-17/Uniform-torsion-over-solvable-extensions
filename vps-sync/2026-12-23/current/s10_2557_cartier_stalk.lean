import Mathlib

namespace Q473.CE74.CartierStalk

variable {R : Type*} [CommRing R]

private theorem extractPower (a z : R) (j : ℕ) (h : z ∈ Ideal.span ({a} : Set R) ^ j) : ∃ y, z = a ^ j * y := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  exact h

noncomputable def powerBasis (a : R) (reg : Function.Injective (fun x : R => a * x)) (j : ℕ) :
    R ≃ₗ[R] ↥((Ideal.span ({a} : Set R)) ^ j) := by
  let f : R →ₗ[R] ↥((Ideal.span ({a} : Set R)) ^ j) :=
    { toFun := fun x => ⟨a ^ j * x, by
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact dvd_mul_right _ _⟩
      map_add' := by intro x y; apply Subtype.ext; exact mul_add _ _ _
      map_smul' := by
        intro r x
        apply Subtype.ext
        change a ^ j * (r * x) = r * (a ^ j * x)
        ring }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · have hi (n : ℕ) : Function.Injective (fun x : R => a ^ n * x) := by
      induction n with
      | zero => intro x y h; simpa using h
      | succ n ih =>
        intro x y h
        apply ih
        apply reg
        simpa only [pow_succ', mul_assoc] using h
    intro x y h
    exact hi j (congrArg Subtype.val h)
  · intro x
    obtain ⟨y, hy⟩ := extractPower a x.val j x.property
    exact ⟨y, Subtype.ext hy.symm⟩

theorem exact_power_restriction (a : R)
    (reg : Function.Injective (fun x : R => a * x)) (j : ℕ) :
    let I := Ideal.span ({a} : Set R)
    let inc := Submodule.inclusion (show I ^ (j+1) ≤ I ^ j from
      Ideal.pow_le_pow_right (Nat.le_succ j))
    let res := I.mkQ.comp (powerBasis a reg j).symm.toLinearMap
    Function.Injective inc ∧ Function.Exact inc res ∧ Function.Surjective res := by
  intro I inc res
  have coord (x : ↥(I ^ j)) :
      x.val = a ^ j * (powerBasis a reg j).symm x :=
    congrArg Subtype.val ((powerBasis a reg j).apply_symm_apply x).symm
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    exact Subtype.ext (show (inc x).val = (inc y).val from congrArg Subtype.val h)
  · intro x
    change I.mkQ ((powerBasis a reg j).symm x) = 0 ↔ ∃ y, inc y = x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hx
      refine ⟨⟨x.val, ?_⟩, rfl⟩
      rw [pow_succ, coord x]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton a)) j) hx
    · rintro ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := extractPower a y.val (j+1) y.property
      have hz2 : y.val = (a ^ j * a) * z := by simpa only [pow_succ] using hz
      have he : inc y = powerBasis a reg j (a * z) := by
        apply Subtype.ext
        change y.val = a ^ j * (a * z)
        rw [hz2, mul_assoc]
      rw [he, LinearEquiv.symm_apply_apply]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  · intro y
    obtain ⟨z, hz⟩ := I.mkQ_surjective y
    refine ⟨powerBasis a reg j z, ?_⟩
    change I.mkQ ((powerBasis a reg j).symm (powerBasis a reg j z)) = y
    rwa [LinearEquiv.symm_apply_apply]

end Q473.CE74.CartierStalk
#print axioms Q473.CE74.CartierStalk.exact_power_restriction

namespace Q473.CE74.CartierStalk
open scoped TensorProduct
variable {R F M N P : Type*} [CommRing R]
  [AddCommGroup F] [Module R F] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

noncomputable def trivialize (e : F ≃ₗ[R] R) (M : Type*) [AddCommGroup M] [Module R M] :
    (F ⊗[R] M) ≃ₗ[R] M :=
  (TensorProduct.congr e (LinearEquiv.refl R M)).trans (TensorProduct.lid R M)

theorem trivialize_natural (e : F ≃ₗ[R] R) (f : M →ₗ[R] N) (x : F ⊗[R] M) :
    trivialize e N (f.lTensor F x) = f (trivialize e M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [trivialize]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem exact_trivialized (e : F ≃ₗ[R] R) (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (h : Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g) :
    Function.Injective (f.lTensor F) ∧ Function.Exact (f.lTensor F) (g.lTensor F) ∧
    Function.Surjective (g.lTensor F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y he
    apply (trivialize e M).injective
    apply h.1
    rw [← trivialize_natural, ← trivialize_natural, he]
  · intro x
    constructor
    · intro hx
      have hz : g (trivialize e N x) = 0 := by
        rw [← trivialize_natural, hx, map_zero]
      obtain ⟨y, hy⟩ := (h.2.1 _).mp hz
      refine ⟨(trivialize e M).symm y, (trivialize e N).injective ?_⟩
      rwa [trivialize_natural, LinearEquiv.apply_symm_apply]
    · rintro ⟨y, rfl⟩
      apply (trivialize e P).injective
      rw [map_zero, trivialize_natural, trivialize_natural]
      exact (h.2.1 _).mpr ⟨_, rfl⟩
  · intro z
    obtain ⟨y, hy⟩ := h.2.2 (trivialize e P z)
    refine ⟨(trivialize e N).symm y, (trivialize e P).injective ?_⟩
    rwa [trivialize_natural, LinearEquiv.apply_symm_apply]

theorem exact_tensor_power_restriction (e : F ≃ₗ[R] R) (a : R)
    (reg : Function.Injective (fun x : R => a * x)) (j : ℕ) :
    let I := Ideal.span ({a} : Set R)
    let inc := Submodule.inclusion (show I ^ (j+1) ≤ I ^ j from
      Ideal.pow_le_pow_right (Nat.le_succ j))
    let res := I.mkQ.comp (powerBasis a reg j).symm.toLinearMap
    Function.Injective (inc.lTensor F) ∧ Function.Exact (inc.lTensor F) (res.lTensor F) ∧
      Function.Surjective (res.lTensor F) := by
  intro I inc res
  exact exact_trivialized e inc res (exact_power_restriction a reg j)

theorem inclusion_coordinates (a : R)
    (reg : Function.Injective (fun x : R => a * x)) (j : ℕ) (x : R) :
    let I := Ideal.span ({a} : Set R)
    let inc := Submodule.inclusion (show I ^ (j+1) ≤ I ^ j from
      Ideal.pow_le_pow_right (Nat.le_succ j))
    inc (powerBasis a reg (j+1) x) = powerBasis a reg j (a * x) := by
  intro I inc
  apply Subtype.ext
  change a ^ (j+1) * x = a ^ j * (a * x)
  rw [pow_succ, mul_assoc]
end Q473.CE74.CartierStalk
#print axioms Q473.CE74.CartierStalk.exact_tensor_power_restriction
