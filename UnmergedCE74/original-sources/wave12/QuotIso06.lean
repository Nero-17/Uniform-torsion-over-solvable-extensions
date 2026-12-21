import Q473.Limit.IsogenyInput

namespace Q473Plus.Lie.Nearby
open Q473.Limit Q473.Rank

theorem quot_iso_joint06 {p k C : ℕ} [Fact p.Prime]
    {I N σ : Type} [Fintype I] [Fintype N] [Fintype σ]
    (A : σ → Matrix N N ℤ) (S : Set ↥(padicLattice p (I × N)))
    (iso : HasIsogenyData A S k C) :
    ∃ (π t α : Module.End ℤ_[p] (I × N → ℤ_[p])) (c : I → I → σ → ℤ_[p]),
      (∀ x, t (π x) = (p : ℤ_[p])^k • x) ∧
      (∀ y, π (t y) = (p : ℤ_[p])^k • y) ∧
      (LinearMap.ker (torsionReduction (p^k) π)).comap
        (multipleLattice ℤ_[p] (I × N → ℤ_[p]) (p^k)).mkQ = LinearMap.range t ∧
      (∀ x, x ∈ LinearMap.range t ↔ padicLatticeEquiv p (I × N) x ∈ S) ∧
      (∀ x, integralBlockAction A (RingHom.id ℤ_[p]) c x = t (α x)) ∧
      (∀ x, padicLatticeEquiv p (I × N)
        (integralBlockAction A (RingHom.id ℤ_[p]) c x) ∈ S) ∧
      (∀ v, padicLatticeEquiv p (I × N) v ∈ S →
        ∃ x, integralBlockAction A (RingHom.id ℤ_[p]) c x =
          (p : ℤ_[p])^(Nat.log p C) • v) := by
  obtain ⟨π,t,α,e,c,left,right,order,bound,mark,comp⟩ := iso
  let q := (p : ℤ_[p])^k
  have cast (x : I × N → ℤ_[p]) : q • x = (p^k : ℕ) • x := by
    unfold q
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  have inj : Function.Injective fun x : I × N → ℤ_[p] => q • x := by
    intro x y h
    funext i
    have hq : q ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    exact mul_left_cancel₀ hq (show q * x i = q * y i from congrFun h i)
  have cancel : Function.Injective (fun x : I × N → ℤ_[p] => (p^k : ℕ) • x) := by
    intro x y h
    apply inj
    rw [cast x, cast y]
    exact h
  have kernel := preimage_reduced_kernel π t cancel left right
  obtain ⟨lower, upper⟩ := lattice_image_bounds π t α (Fact.out : p.Prime).one_lt
    cancel left right order bound _ rfl
  refine ⟨π, t, α, c, fun x => (left x).trans (cast x).symm,
    fun y => (right y).trans (cast y).symm, kernel, ?_, comp, ?_, ?_⟩
  · intro x
    rw [← kernel]
    exact mark x
  · intro x
    change q • x = q • y
    rw [comp]
    exact (mark _).mp (upper (LinearMap.mem_range_self (t.comp α) x))
  · intro v hv
    obtain ⟨x,hx⟩ := lower v ((mark v).mpr hv)
    refine ⟨x, ?_⟩
    rw [comp, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact hx

#print axioms quot_iso_joint06
end Q473Plus.Lie.Nearby

