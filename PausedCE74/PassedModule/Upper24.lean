import Finite09

namespace Cartier473
open scoped Pointwise
variable {R A : Type*} [CommRing R] [CommRing A] [DecidableEq R]

theorem chart_products24 (φ : R →+* A) (g : Finset R)
    (K : Ideal A) (n : ℕ)
    (hg : Ideal.span (φ '' (↑g : Set R)) = K) :
    Ideal.span (φ '' (↑(g ^ n) : Set R)) = K ^ n := by
  rw [← Ideal.map_span, products_span09, Ideal.map_pow, Ideal.map_span, hg]

theorem upper24 (φ : R →+* A) (p : R) (hp : φ p = 1)
    (I : Ideal R) (K H J : Ideal A) (g t : Finset R) (N : ℕ)
    (hg : Ideal.span (φ '' (↑g : Set R)) = K)
    (ht : ∀ y ∈ t, φ y ∈ H)
    (hI : I ≤ Ideal.comap φ J)
    (hc : ∀ x ∈ g ^ (2 * N), ∃ d : ℕ, ∃ c : R → R,
      p ^ d * x - (∑ y ∈ t, c y * y) ∈ I) :
    K ^ (2 * N) ≤ H ⊔ J := by
  rw [← chart_products24 φ g K (2 * N) hg]
  apply Ideal.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  change φ x ∈ H ⊔ J
  obtain ⟨d, c, h⟩ := hc x hx
  have hd : φ (p ^ d * x - (∑ y ∈ t, c y * y)) ∈ J := hI h
  rw [map_sub, map_mul, map_pow, hp, one_pow, one_mul] at hd
  have hs : φ (∑ y ∈ t, c y * y) ∈ H := by
    rw [map_sum]
    apply Ideal.sum_mem
    intro y hy
    rw [map_mul]
    exact H.mul_mem_left _ (ht y hy)
  have hu := (show J ≤ H ⊔ J from le_sup_right) hd
  have hv := (show H ≤ H ⊔ J from le_sup_left) hs
  simpa only [sub_add_cancel] using (H ⊔ J).add_mem hu hv

theorem upper_single24 (φ : R →+* A) (p : R) (hp : φ p = 1)
    (I : Ideal R) (K H J : Ideal A) (g : Finset R) (f : R) (N D : ℕ)
    (hg : Ideal.span (φ '' (↑g : Set R)) = K)
    (hf : φ f ∈ H) (hI : I ≤ Ideal.comap φ J)
    (hc : ∀ x ∈ g ^ (2 * N), ∃ c : R, p ^ D * x - c * f ∈ I) :
    K ^ (2 * N) ≤ H ⊔ J := by
  refine upper24 φ p hp I K H J g {f} N hg ?_ hI ?_
  · intro y hy
    rw [Finset.mem_singleton.mp hy]
    exact hf
  · intro x hx
    obtain ⟨c, h⟩ := hc x hx
    exact ⟨D, fun _ => c, by simpa only [Finset.sum_singleton] using h⟩

end Cartier473

