import Finite09

namespace Cartier473
open scoped Pointwise
variable {A : Type*} [CommRing A] [DecidableEq A]

theorem coefficient_upper12 (H J : Ideal A) (t : Finset A)
    (ht : Ideal.span (↑t : Set A) = H) (x : A) (c : A → A)
    (hc : x - (∑ y ∈ t, c y * y) ∈ J) : x ∈ H ⊔ J := by
  have hsum : (∑ y ∈ t, c y * y) ∈ H := by
    rw [← ht]
    exact Ideal.sum_mem _ fun y hy => Ideal.mul_mem_left _ _ (Ideal.subset_span hy)
  have hu : x - (∑ y ∈ t, c y * y) ∈ H ⊔ J :=
    (show J ≤ H ⊔ J from le_sup_right) hc
  have hv : (∑ y ∈ t, c y * y) ∈ H ⊔ J :=
    (show H ≤ H ⊔ J from le_sup_left) hsum
  simpa only [sub_add_cancel] using (H ⊔ J).add_mem hu hv

theorem charts_upper12 {ι : Type*} (H J : ι → Ideal A) (g t : ι → Finset A)
    (N : ℕ) (ht : ∀ i, Ideal.span (↑(t i) : Set A) = H i)
    (c : ι → A → A → A)
    (hc : ∀ i, ∀ x ∈ g i ^ (2 * N), x - (∑ y ∈ t i, c i x y * y) ∈ J i) :
    ∀ i, ∀ x ∈ g i ^ (2 * N), x ∈ H i ⊔ J i :=
  fun i x hx => coefficient_upper12 _ _ _ (ht i) x (c i x) (hc i x hx)

theorem charts_finite12 {ι : Type*} (K H J : ι → Ideal A) (g t : ι → Finset A)
    (N : ℕ) (hg : ∀ i, Ideal.span (↑(g i) : Set A) = K i)
    (ht : ∀ i, Ideal.span (↑(t i) : Set A) = H i)
    (c : ι → A → A → A)
    (hc : ∀ i, ∀ x ∈ g i ^ (2 * N), x - (∑ y ∈ t i, c i x y * y) ∈ J i) :
    (∀ i, K i ^ (2 * N) ⊔ J i = H i ⊔ J i) ↔
      ∀ i, ∀ y ∈ t i, y ∈ K i ^ (2 * N) ⊔ J i := by
  constructor
  · intro h i
    exact ((finite09 _ _ _ N _ _ (hg i) (ht i)).mp (h i)).2
  · intro h i
    exact (finite09 _ _ _ N _ _ (hg i) (ht i)).mpr
      ⟨charts_upper12 H J g t N ht c hc i, h i⟩

end Cartier473
