import EqualDegree53
import Finite09

open MvPolynomial
open scoped Pointwise
namespace Cartier473

theorem actualGenerators55 {k ι A : Type*} [CommRing k] [CommRing A] [DecidableEq ι]
    [DecidableEq (MvPolynomial ι k)] (i : ι)
    (q : MvPolynomial {r : ι // r ≠ i} k →+* A)
    (N D : ℕ) (K J : Ideal (MvPolynomial ι k))
    (g h : Finset (MvPolynomial ι k)) (L : MvPolynomial ι k)
    (gK : Ideal.span (↑g : Set (MvPolynomial ι k)) = K)
    (hJ : Ideal.span (↑h : Set (MvPolynomial ι k)) = J)
    (dg : ∀ a ∈ g ^ (2 * N), ∃ d ≤ D, a.IsHomogeneous d)
    (dh : ∀ a ∈ h, ∃ d ≤ D, a.IsHomogeneous d)
    (hl : L.IsHomogeneous 1) (pos : 1 ≤ D)
    (test : ∀ a : MvPolynomial ι k, a.IsHomogeneous D →
      (a ∈ K ^ (2 * N) ⊔ J ↔ a ∈ Ideal.span {L} ⊔ J)) :
    Ideal.map q (Ideal.map (dehom11 k i) (K ^ (2 * N) ⊔ J)) =
      Ideal.map q (Ideal.map (dehom11 k i) (Ideal.span {L} ⊔ J)) := by
  refine equalDegreeSection53 i q D _ _
    ((↑(g ^ (2 * N)) : Set (MvPolynomial ι k)) ∪ ↑h)
    ({L} ∪ (↑h : Set (MvPolynomial ι k))) ?_ ?_ ?_ ?_ test
  · rw [Ideal.span_union, products_span09, gK, hJ]
  · rw [Ideal.span_union, hJ]
  · intro a ha
    rcases ha with ha | ha
    · exact dg a ha
    · exact dh a ha
  · intro a ha
    rcases ha with ha | ha
    · obtain rfl := Set.mem_singleton_iff.mp ha
      exact ⟨1, pos, hl⟩
    · exact dh a ha

end Cartier473
