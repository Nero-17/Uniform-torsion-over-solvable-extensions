import TowerExactHilbert
open Module
namespace Q473Plus.Cad

/-- Over the generic field of a boundary divisor, use the successive
truncations R/(π^j). The injection is multiplication by π and the
surjection is reduction to the residue field. -/
structure TowerDVRLayers (K : Type) [Field K] (e f : ℕ) where
  residue : Type
  [field : Field residue]
  [algebra : Algebra K residue]
  [finite : FiniteDimensional K residue]
  degree : finrank K residue = f
  truncation : ℕ → Type
  [add : ∀ j, AddCommGroup (truncation j)]
  [moduleK : ∀ j, Module K (truncation j)]
  [finiteK : ∀ j, FiniteDimensional K (truncation j)]
  zero : finrank K (truncation 0) = 0
  layers : ∀ j < e, ∃ i : truncation j →ₗ[K] truncation (j+1),
    ∃ p : truncation (j+1) →ₗ[K] residue,
      Function.Injective i ∧ Function.Surjective p ∧ LinearMap.range i = LinearMap.ker p

attribute [instance] TowerDVRLayers.field TowerDVRLayers.algebra TowerDVRLayers.finite
  TowerDVRLayers.add TowerDVRLayers.moduleK TowerDVRLayers.finiteK

theorem tower_dvr_single_length {K : Type} [Field K] {e f : ℕ}
    (D : TowerDVRLayers K e f) :
    finrank K (D.truncation e) = e * f := by
  suffices ∀ j ≤ e, finrank K (D.truncation j) = j * f from this e le_rfl
  intro j
  induction j with
  | zero => intro _; simpa using D.zero
  | succ j ih =>
    intro hj
    obtain ⟨i, p, hi, hp, he⟩ := D.layers j hj
    have h := p.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hp, finrank_top, ← he,
      LinearMap.finrank_range_of_inj hi, D.degree, ih (by omega)] at h
    exact h.symm.trans (by rw [Nat.succ_mul, Nat.add_comm])

theorem tower_dvr_marked_length {K : Type} [Field K] {C : Type}
    (marked : Finset C) (e deg : C → ℕ)
    (D : ∀ x, TowerDVRLayers K (e x) (deg x)) :
    (∑ x ∈ marked, finrank K ((D x).truncation (e x))) =
      ∑ x ∈ marked, e x * deg x := by
  exact Finset.sum_congr rfl fun x _ => tower_dvr_single_length (D x)

#print axioms tower_dvr_marked_length
end Q473Plus.Cad
