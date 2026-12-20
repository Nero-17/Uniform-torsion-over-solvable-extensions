import ExactStable288

namespace Q473Plus.Exact
open Filter

/-- CE74 lines 383–400. The common cut for the two BCH remainders,
using the ball exponent of the bracket lattice. Depths may be signed. -/
theorem bracket_error_cut_383 (d c C D : ℤ) :
    (2 * d + c + 1 ≤ 3 * d - C ∧ 2 * d + c + 1 ≤ 4 * d - D) ↔
      max (c + C + 1) ((c + D + 2) / 2) ≤ d := by
  rw [max_le_iff]
  omega

/-- The same depth works simultaneously on all simple ideals. -/
theorem bracket_error_eventually_383 {ι : Type*} [Finite ι]
    (d : ι → ℕ → ℤ) (c C D : ℤ)
    (deep : ∀ i, Filter.Tendsto (d i) Filter.atTop Filter.atTop) :
    ∀ᶠ h in Filter.atTop, ∀ i,
      2 * d i h + c + 1 ≤ 3 * d i h - C ∧
      2 * d i h + c + 1 ≤ 4 * d i h - D := by
  apply Filter.eventually_all.mpr
  intro i
  exact ((deep i).eventually (Filter.eventually_ge_atTop
    (max (c + C + 1) ((c + D + 2) / 2)))).mono fun h hh =>
      (bracket_error_cut_383 (d i h) c C D).mpr hh

end Q473Plus.Exact
