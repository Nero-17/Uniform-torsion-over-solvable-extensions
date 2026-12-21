import Kummer473ClosedCycleBound110
namespace Q473.Kummer473
open AlgebraicGeometry Finset
open scoped Classical

theorem infiniteMarkIco114 (ε v : ℝ) (hε : 0 < ε) (hv : 0 < v)
    (e : ℕ) (he : 0 < e) :
    ε * (e : ℝ) * v < 1 ↔ e ∈ Finset.Ico 1 ⌈1 / (ε*v)⌉₊ := by
  rw [Finset.mem_Ico, and_iff_right (show 1 ≤ e from he), Nat.lt_ceil, lt_div_iff₀ (mul_pos hε hv)]
  rw [mul_comm ε (e : ℝ), mul_assoc]

theorem infiniteMarkSet114 {K : Type} [Field K] {C : Scheme.{0}}
    [∀ x : C, Algebra K (C.residueField x)] (ε v : ℝ) (hε : 0 < ε) (hv : 0 < v)
    (e : C → ℕ) (x : C) :
    (ε * (e x : ℝ) * v < 1 ∧ IsClosed ({x} : Set C) ∧
      FiniteDimensional K (C.residueField x)) ↔
    (e x < ⌈1 / (ε*v)⌉₊ ∧ IsClosed ({x} : Set C) ∧
      FiniteDimensional K (C.residueField x)) := by
  rw [Nat.lt_ceil, lt_div_iff₀ (mul_pos hε hv), mul_comm ε (e x : ℝ), mul_assoc]

end Q473.Kummer473
