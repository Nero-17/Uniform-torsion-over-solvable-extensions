import Mathlib
namespace Q473Plus.Cad
open scoped Classical in
theorem volume_ray_base_orders (m e l d w : ℕ) (ε s : ℝ) (finite : Prop)
    (hs : 0 < s) (hl : (l : ℝ) = m * ε)
    (hd : finite → ε * w < 1 → (d : ℝ) * s = m) :
    (m : ℝ) * (ε * e * w + (if finite ∧ ε * w < 1 then (e : ℝ) / s else 0)) ≤
      ((l * e * w + d * e : ℕ) : ℝ) := by
  push_cast
  rw [hl, mul_add]
  apply add_le_add
  · exact le_of_eq (by ring)
  · split
    · rename_i h
      rw [← hd h.1 h.2]
      exact le_of_eq (by field_simp; ring)
    · rw [mul_zero]
      positivity
end Q473Plus.Cad
