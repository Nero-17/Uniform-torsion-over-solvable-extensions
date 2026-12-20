import Mathlib

namespace Q473.Legendre473

variable {R : Type*} [CommRing R]

theorem basicOpen_pair_cover {x y : R} (h : IsCoprime x y) :
    PrimeSpectrum.basicOpen x ⊔ PrimeSpectrum.basicOpen y = ⊤ := by
  obtain ⟨u, v, huv⟩ := h
  apply top_unique
  intro p _
  change p ∈ PrimeSpectrum.basicOpen x ∨ p ∈ PrimeSpectrum.basicOpen y
  rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.mem_basicOpen]
  by_cases hx : x ∈ p.asIdeal
  · right
    intro hy
    have h1 := p.asIdeal.add_mem (p.asIdeal.mul_mem_left u hx)
      (p.asIdeal.mul_mem_left v hy)
    rw [huv] at h1
    exact p.isPrime.ne_top (p.asIdeal.eq_top_iff_one.mpr h1)
  · exact Or.inl hx

theorem translate_pair_coprime {a b r s t : R}
    (hunit : IsUnit ((r - s) * (r - t))) (h : IsCoprime a b) :
    IsCoprime (a - r * b) (r * (a - r * b) + (r - s) * (r - t) * b) := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨w, hw⟩ := hunit
  have hinv : (↑(w⁻¹) : R) * ((r - s) * (r - t)) = 1 := by
    rw [← hw]
    exact w.inv_val
  refine ⟨u - (u * r + v) * (↑(w⁻¹) : R) * r, (u * r + v) * (↑(w⁻¹) : R), ?_⟩
  linear_combination huv + (u * r + v) * b * hinv

theorem translate_pair_cover {a b r s t : R}
    (hunit : IsUnit ((r - s) * (r - t))) (h : IsCoprime a b) :
    PrimeSpectrum.basicOpen (a - r * b) ⊔
      PrimeSpectrum.basicOpen (r * (a - r * b) + (r - s) * (r - t) * b) = ⊤ :=
  basicOpen_pair_cover (translate_pair_coprime hunit h)

end Q473.Legendre473
