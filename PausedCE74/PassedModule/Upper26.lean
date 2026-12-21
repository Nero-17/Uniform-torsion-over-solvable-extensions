import Upper24
import JoinProducts13

namespace Cartier473
open scoped Pointwise

theorem upper26 {ι k A : Type} [DecidableEq ι] [CommRing k] [CommRing A]
    [DecidableEq (MvPolynomial ι k)] (j : ι) (φ : MvPolynomial ι k →+* A)
    (hp : φ (MvPolynomial.X j) = 1)
    (K J : Ideal (MvPolynomial ι k)) (L : MvPolynomial ι k)
    (g : Finset (MvPolynomial ι k)) (N D : ℕ)
    (gen : Ideal.span (↑g : Set (MvPolynomial ι k)) = K)
    (deg : ∀ a ∈ g ^ (2 * N), ∃ d ≤ D, a.IsHomogeneous d)
    (test : ∀ a : MvPolynomial ι k, a.IsHomogeneous D →
      a ∈ K ^ (2 * N) → a ∈ Ideal.span {L} ⊔ J) :
    (Ideal.map φ K) ^ (2 * N) ≤ Ideal.span {φ L} ⊔ Ideal.map φ J := by
  have up := singleDegreeTest13 j D (K ^ (2 * N)) (Ideal.span {L} ⊔ J)
    (↑(g ^ (2 * N)) : Set (MvPolynomial ι k)) (by rw [products_span09, gen]) deg test
  refine upper24 φ (MvPolynomial.X j) hp J (Ideal.map φ K) (Ideal.span {φ L})
    (Ideal.map φ J) g {L} N ?_ ?_ ?_ ?_
  · rw [← Ideal.map_span, gen]
  · intro y hy
    rw [Finset.mem_singleton.mp hy]
    exact Ideal.subset_span (Set.mem_singleton _)
  · intro x hx
    exact Ideal.mem_map_of_mem φ hx
  · intro x hx
    obtain ⟨m, hm⟩ := up x hx
    obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp hm
    obtain ⟨c, h⟩ := Ideal.mem_span_singleton.mp hu
    refine ⟨m, fun _ => c, ?_⟩
    rw [Finset.sum_singleton, mul_comm c L, ← h, ← he, add_sub_cancel_left]
    exact hv

end Cartier473
