import Finite09

namespace Cartier473
open scoped Pointwise
variable {A : Type*} [CommRing A] [DecidableEq A]

theorem equation_lower12 (J : Ideal A) (g : Finset A) (n : ℕ) (h : A)
    (c : A → A) (e : h - (∑ x ∈ g ^ n, c x * x) ∈ J) :
    h ∈ Ideal.span (↑g : Set A) ^ n ⊔ J := by
  have hs : (∑ x ∈ g ^ n, c x * x) ∈ Ideal.span (↑g : Set A) ^ n := by
    rw [← products_span09]
    exact Submodule.sum_mem _ (fun x hx =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span hx))
  exact Submodule.mem_sup.mpr ⟨_, hs, _, e, by abel⟩

theorem chart_lower12 (J : Ideal A) (g : Finset A) (N : ℕ) (h : A)
    (c : A → A) (e : h - (∑ x ∈ g ^ (2 * N), c x * x) ∈ J) :
    Ideal.span ({h} : Set A) ⊔ J ≤ Ideal.span (↑g : Set A) ^ (2 * N) ⊔ J := by
  exact sup_le (Ideal.span_le.mpr (by
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact equation_lower12 J g (2 * N) _ c e)) le_sup_right

theorem power_test_lower12 {ι : Type*} (J K : ι → Ideal A)
    (g : ι → Finset A) (N : ℕ) (h : ι → A)
    (hg : ∀ i, Ideal.span (↑(g i) : Set A) = K i)
    (c : ι → A → A)
    (e : ∀ i, h i - (∑ x ∈ (g i) ^ (2 * N), c i x * x) ∈ J i)
    (upper : ∀ i, ∀ x ∈ (g i) ^ (2 * N), x ∈ Ideal.span ({h i} : Set A) ⊔ J i) :
    ∀ i, K i ^ (2 * N) ⊔ J i = Ideal.span ({h i} : Set A) ⊔ J i := by
  intro i
  refine (finite09 (K i) (J i) (Ideal.span ({h i} : Set A)) N
    (g i) {h i} (hg i) (by simp)).mpr ⟨upper i, ?_⟩
  intro y hy
  rw [← hg i]
  exact chart_lower12 (J i) (g i) N (h i) (c i) (e i)
    (show y ∈ Ideal.span ({h i} : Set A) ⊔ J i from
      (show Ideal.span ({h i} : Set A) ≤ Ideal.span ({h i} : Set A) ⊔ J i from
        le_sup_left) (Ideal.subset_span (by simpa using hy)))

end Cartier473
