import Mathlib

namespace Q473.Coord361
open Module
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {V J : Type*} [AddCommGroup V]
  [Module ℚ_[p] V] (b : Basis J ℚ_[p] V)

def D (x : V) : Set ℤ :=
  {z | ∃ j, b.coord j x ≠ 0 ∧ (b.coord j x).valuation = z}

theorem shift (x : V) (k z : ℤ) :
    z ∈ D b (((p : ℚ_[p]) ^ (-k)) • x) ↔ z + k ∈ D b x := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hn := zpow_ne_zero (-k) hp
  simp only [D, Set.mem_setOf_eq]
  apply exists_congr
  intro j
  rw [map_smul, smul_eq_mul]
  by_cases h : b.coord j x = 0
  · simp [h]
  rw [Padic.valuation_mul hn h, Padic.valuation_zpow, Padic.valuation_p, mul_one]
  rw [and_iff_right (mul_ne_zero hn h), and_iff_right h]
  omega

variable [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]

noncomputable def P : Submodule ℤ_[p] V := Submodule.span ℤ_[p] (Set.range b)

theorem integral [Finite J] (x : V) :
    x ∈ P b ↔ ∀ z ∈ D b x, 0 ≤ z := by
  classical
  constructor
  · intro hx z hz
    obtain ⟨j,hj,rfl⟩ := hz
    let f := Algebra.linearMap ℤ_[p] ℚ_[p]
    let L := (b.coord j).restrictScalars ℤ_[p]
    have sub : P b ≤ (LinearMap.range f).comap L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change b.repr (b i) j ∈ LinearMap.range f
      rw [b.repr_self, Finsupp.single_apply]
      split
      · exact ⟨1, by simp [f]⟩
      · exact ⟨0, map_zero f⟩
    obtain ⟨a,ha⟩ := (show b.coord j x ∈ LinearMap.range f from sub hx)
    rw [← ha]
    exact PadicInt.valuation_coe_nonneg
  · intro h
    letI := Fintype.ofFinite J
    rw [← b.sum_repr x]
    apply Submodule.sum_mem
    intro j _
    have bound : ‖b.coord j x‖ ≤ 1 := by
      by_cases hj : b.coord j x = 0
      · simp [hj]
      rw [Padic.norm_eq_zpow_neg_valuation hj]
      calc
        _ ≤ (p : ℝ) ^ (0 : ℤ) := (zpow_le_zpow_iff_right₀
          (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)).mpr
            (neg_nonpos.mpr (h _ ⟨j,hj,rfl⟩))
        _ = 1 := zpow_zero _
    let a : ℤ_[p] := ⟨b.coord j x, bound⟩
    have hm : a • b j ∈ P b := (P b).smul_mem a (Submodule.subset_span ⟨j,rfl⟩)
    rw [← IsScalarTower.algebraMap_smul ℚ_[p] a (b j)] at hm
    exact hm

theorem inside [Finite J] (x : V) (k : ℤ) :
    x ∈ ((p : ℚ_[p]) ^ k) • (P b : Set V) ↔ ∀ z ∈ D b x, k ≤ z := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hn := zpow_ne_zero k hp
  have heq : x ∈ ((p : ℚ_[p]) ^ k) • (P b : Set V) ↔
      ((p : ℚ_[p]) ^ (-k)) • x ∈ P b := by
    rw [zpow_neg]
    constructor
    · rintro ⟨y,hy,rfl⟩
      rwa [inv_smul_smul₀ hn]
    · intro hy
      exact ⟨_,hy,smul_inv_smul₀ hn x⟩
  rw [heq, integral]
  constructor
  · intro h z hz
    have h' := h (z-k) ((shift b x k (z-k)).mpr (by simpa using hz))
    omega
  · intro h z hz
    have h' := h _ ((shift b x k z).mp hz)
    omega

section Blocks
variable {I : Type*} {W : I → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module ℚ_[p] (W i)] [∀ i, Module ℤ_[p] (W i)]
  [∀ i, IsScalarTower ℤ_[p] ℚ_[p] (W i)] {K : I → Type*} [∀ i, Finite (K i)]

theorem projected (B : ∀ i, Basis (K i) ℚ_[p] (W i)) (M : ℕ → Set (∀ i, W i)) :
    (∀ h i (k : ℤ), (∀ x ∈ M h, x i ∈ ((p : ℚ_[p]) ^ k) • (P (B i) : Set (W i))) ↔
      ∀ x ∈ M h, ∀ z ∈ D (B i) (x i), k ≤ z) ∧
    (∀ (d : I → ℤ) (x : ∀ i, W i) i z,
      z ∈ D (B i) (((p : ℚ_[p]) ^ (-d i)) • x i) ↔ z + d i ∈ D (B i) (x i)) := by
  constructor
  · intro h i k
    simp only [inside]
  · intro d x i z
    exact shift (B i) (x i) (d i) z

end Blocks
end Q473.Coord361
