import Mathlib

namespace Q473.CE74.Bounds361
open Module
variable {p : ℕ} [Fact p.Prime]

private theorem lower {W : Type*} [AddCommGroup W] [Module ℤ_[p] W]
    {J : Type*} [Finite J] (L : J → W →ₗ[ℤ_[p]] ℚ_[p])
    (M : Submodule ℤ_[p] W) (fg : M.FG) :
    ∃ a : ℤ, ∀ x ∈ M, ∀ j, L j x ≠ 0 → a ≤ (L j x).valuation := by
  obtain ⟨S, rfl⟩ := fg
  obtain ⟨a, ha⟩ := (Set.finite_range
    (fun t : ↥S × J => (L t.2 t.1.val).valuation)).bddBelow
  refine ⟨a, ?_⟩
  intro x hx j
  induction hx using Submodule.span_induction with
  | mem x hx => exact fun _ => ha ⟨(⟨x, hx⟩, j), rfl⟩
  | zero => simp
  | add x y _ _ ix iy =>
    rw [map_add]
    intro h
    by_cases hx : L j x = 0
    · rw [hx, zero_add] at h ⊢
      exact iy h
    by_cases hy : L j y = 0
    · rw [hy, add_zero] at h ⊢
      exact ix h
    exact (le_min (ix hx) (iy hy)).trans (Padic.le_valuation_add h)
  | smul c x _ ih =>
    rw [map_smul]
    change (c : ℚ_[p]) * L j x ≠ 0 → a ≤ ((c : ℚ_[p]) * L j x).valuation
    intro h
    obtain ⟨hc, hx⟩ := mul_ne_zero_iff.mp h
    rw [Padic.valuation_mul hc hx]
    have pos : 0 ≤ (c : ℚ_[p]).valuation := PadicInt.valuation_coe_nonneg
    exact (ih hx).trans (le_add_of_nonneg_left pos)

variable {I : Type*} {V : I → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℚ_[p] (V i)] [∀ i, Module ℤ_[p] (V i)]
    [∀ i, IsScalarTower ℤ_[p] ℚ_[p] (V i)]
    {J : I → Type*} [∀ i, Finite (J i)]

theorem coordinate_bounds (M : Submodule ℤ_[p] (∀ i, V i)) (fg : M.FG)
    (full : Submodule.span ℚ_[p] (M : Set (∀ i, V i)) = ⊤)
    (b : ∀ i, Basis (J i) ℚ_[p] (V i)) (i : I) [Nontrivial (V i)] :
    let D : Set ℤ := {a | ∃ x ∈ M, ∃ j, (b i).coord j (x i) ≠ 0 ∧
      ((b i).coord j (x i)).valuation = a}
    D.Nonempty ∧ BddBelow D := by
  classical
  let πi : (∀ k, V k) →ₗ[ℚ_[p]] V i := LinearMap.proj i
  constructor
  · have nz : ∃ x ∈ M, x i ≠ 0 := by
      by_contra! h
      have sub : Submodule.span ℚ_[p] (M : Set (∀ k, V k)) ≤ LinearMap.ker πi :=
        Submodule.span_le.mpr fun x hx => LinearMap.mem_ker.mpr (h x hx)
      rw [full] at sub
      obtain ⟨v, hv⟩ := exists_ne (0 : V i)
      have eq : πi (Pi.single i v) = 0 :=
        LinearMap.mem_ker.mp (sub (show Pi.single i v ∈ (⊤ : Submodule ℚ_[p] (∀ k, V k)) from trivial))
      change (Pi.single i v : ∀ k, V k) i = 0 at eq
      exact hv (by simpa using eq)
    obtain ⟨x, hx, hxi⟩ := nz
    obtain ⟨j, hj⟩ := not_forall.mp (mt (b i).forall_coord_eq_zero_iff.mp hxi)
    exact ⟨_, x, hx, j, hj, rfl⟩
  · obtain ⟨a, ha⟩ := lower
      (fun j => (((b i).coord j).comp πi).restrictScalars ℤ_[p]) M fg
    refine ⟨a, ?_⟩
    rintro _ ⟨x, hx, j, hj, rfl⟩
    exact ha x hx j hj

#print axioms coordinate_bounds
end Q473.CE74.Bounds361
