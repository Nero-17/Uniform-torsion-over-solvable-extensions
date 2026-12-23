import Mathlib

namespace Q473.CE74.RatComm1623
noncomputable section
variable {A V : Type*} [Ring A] [Algebra ℚ A] [IsSemisimpleRing A]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [Module Aᵐᵒᵖ V] [IsScalarTower ℚ Aᵐᵒᵖ V] {m n : ℕ}

abbrev central (ρ : Fin m → Matrix (Fin n) (Fin n) ℤ) :=
  Subring.centralizer (Set.range fun i => (ρ i).map (algebraMap ℤ ℚ))

theorem rational_commutant (b : Module.Basis (Fin n) ℚ V)
    (g : Fin m → Aᵐᵒᵖ) (span : Submodule.span ℚ (Set.range g) = ⊤)
    (ρ : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (rep : ∀ i, (ρ i).map (algebraMap ℤ ℚ) =
      LinearMap.toMatrixAlgEquiv b (Algebra.lsmul ℚ ℚ V (g i))) :
    ∃ e : Module.End Aᵐᵒᵖ V ≃+* central ρ,
      (∀ f i j, (e f).val i j = b.repr (f (b j)) i) ∧
      (∀ f h, e (f * h) = e f * e h) ∧ e 1 = 1 ∧ IsSemisimpleRing (central ρ) := by
  let T := LinearMap.toMatrixAlgEquiv b
  let act : Aᵐᵒᵖ →ₐ[ℚ] Module.End ℚ V := Algebra.lsmul ℚ ℚ V
  have mem (f : Module.End Aᵐᵒᵖ V) : T (f.restrictScalars ℚ) ∈ central ρ := by
    apply Subring.mem_centralizer_iff.mpr
    rintro _ ⟨i,rfl⟩
    dsimp only
    rw [rep i]
    change T (act (g i)) * T _ = T _ * T (act (g i))
    rw [← map_mul, ← map_mul]
    apply congrArg T
    apply LinearMap.ext
    intro v
    exact (map_smul f (g i) v).symm
  let φ : Module.End Aᵐᵒᵖ V →+* central ρ :=
    { toFun := fun f => ⟨_,mem f⟩
      map_zero' := Subtype.ext (map_zero T)
      map_one' := Subtype.ext (map_one T)
      map_add' := fun f h => Subtype.ext (map_add T (f.restrictScalars ℚ) (h.restrictScalars ℚ))
      map_mul' := fun f h => Subtype.ext (map_mul T (f.restrictScalars ℚ) (h.restrictScalars ℚ)) }
  have inj : Function.Injective φ := by
    intro f h eq
    have he : f.restrictScalars ℚ = h.restrictScalars ℚ :=
      T.injective (congrArg Subtype.val eq)
    exact LinearMap.ext fun v => LinearMap.congr_fun he v
  have onto : Function.Surjective φ := by
    intro M
    let F := T.symm M.val
    have hF : T F = M.val := T.apply_symm_apply _
    have gen (i : Fin m) : F * act (g i) = act (g i) * F := by
      apply T.injective
      rw [map_mul, map_mul, hF]
      have h := Subring.mem_centralizer_iff.mp M.property _ ⟨i,rfl⟩
      dsimp only at h
      rw [rep i] at h
      exact h.symm
    have lin (a : Aᵐᵒᵖ) (v : V) : F (a • v) = a • F v := by
      have ha : a ∈ Submodule.span ℚ (Set.range g) := by rw [span]; trivial
      refine Submodule.span_induction (p := fun x _ => F (x • v) = x • F v)
        ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨i,rfl⟩
        exact LinearMap.congr_fun (gen i) v
      · rw [zero_smul, map_zero, zero_smul]
      · intro x y _ _ hx hy
        rw [add_smul, map_add, hx, hy, add_smul]
      · intro q x _ hx
        rw [smul_assoc, map_smul, hx, smul_assoc]
    let f : Module.End Aᵐᵒᵖ V :=
      { toFun := F
        map_add' := map_add F
        map_smul' := lin }
    exact ⟨f,Subtype.ext hF⟩
  let e := RingEquiv.ofBijective φ ⟨inj,onto⟩
  letI : Module.Finite Aᵐᵒᵖ V := Module.Finite.of_restrictScalars_finite ℚ Aᵐᵒᵖ V
  refine ⟨e,?_,map_mul e,map_one e,e.isSemisimpleRing_iff.mp
    (IsSemisimpleRing.moduleEnd Aᵐᵒᵖ V)⟩
  intro f i j
  exact LinearMap.toMatrix_apply b b (f.restrictScalars ℚ) i j

end
end Q473.CE74.RatComm1623
