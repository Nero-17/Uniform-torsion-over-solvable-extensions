import Mathlib

namespace Q473

theorem primitive_line_reduction {R K k ι : Type*}
    [CommRing R] [Field K] [Field k]
    (f : R →+* K) (hf : Function.Injective f) (ρ : R →+* k)
    (v w : ι → R) (j : ι) (hj : IsUnit (v j))
    (h : ∃ a : K, ∀ i, f (w i) = a * f (v i)) :
    ρ (v j) ≠ 0 ∧ ∃ b : k, ∀ i, ρ (w i) = b * ρ (v i) := by
  obtain ⟨a, ha⟩ := h
  have hn : ρ (v j) ≠ 0 := (hj.map ρ).ne_zero
  refine ⟨hn, ρ (w j) / ρ (v j), ?_⟩
  intro i
  have hc : w i * v j = w j * v i := by
    apply hf
    rw [map_mul, map_mul, ha i, ha j]
    ring
  rw [div_mul_eq_mul_div, eq_div_iff hn, ← map_mul, ← map_mul, hc]

end Q473
