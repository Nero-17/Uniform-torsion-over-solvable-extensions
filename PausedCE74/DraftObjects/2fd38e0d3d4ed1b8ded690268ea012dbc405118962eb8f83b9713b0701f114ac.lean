import Main08Action

namespace Q473Plus.Main08

/-- Integral coefficients for the four brackets. The scalar map need not be
injective. In the application c is the unit b/p, and d is p^L. -/
theorem integral_mixed_witness {S R : Type*} [CommRing S] [CommRing R]
    (ι : S →+* R) (a c p d x y z t : S) (ω : R)
    (ha : IsUnit (2 * a)) (hc : IsUnit (2 * c)) :
    ∃ i j k l : S,
      let H := traceless (1 : R) 0 0
      let E := traceless (0 : R) 1 0
      let F := traceless (0 : R) 0 1
      let M := mixed (ι a) (ι (p * c)) ω
      ι d • (traceless (ι x) (ι y) (ι z) +
        (ι (p * t) * ω) • (1 : Matrix (Fin 2) (Fin 2) R)) =
      ι i • (ι d • M H H) + ι j • (ι d • M H E) +
      ι k • (ι d • M H F) + ι l • (ι d • M E F) := by
  obtain ⟨u, hu⟩ : ∃ u : S, u * (2 * a) = 1 := by
    obtain ⟨q, hq⟩ := ha
    exact ⟨↑(q⁻¹), by rw [← hq]; exact q.inv_val⟩
  obtain ⟨v, hv⟩ : ∃ v : S, v * (2 * c) = 1 := by
    obtain ⟨q, hq⟩ := hc
    exact ⟨↑(q⁻¹), by rw [← hq]; exact q.inv_val⟩
  refine ⟨v * t - u * x, u * y, -(u * z), 2 * (u * x), ?_⟩
  have h₁ := congrArg ι hu
  have h₂ := congrArg ι hv
  simp only [map_mul, map_ofNat, map_one] at h₁ h₂
  dsimp only
  ext m n
  fin_cases m <;> fin_cases n <;>
    simp [map_ofNat, mixed, traceless, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      smul_eq_mul]
  all_goals
    first
    | linear_combination
        -(ι d * ι x) * h₁ - (ι d * ι p * ι t * ω) * h₂
    | linear_combination -(ι d * ι y) * h₁
    | linear_combination -(ι d * ι z) * h₁
    | linear_combination
        (ι d * ι x) * h₁ - (ι d * ι p * ι t * ω) * h₂

end Q473Plus.Main08


