import UpperLayers67
import SingleDegree13

namespace Cartier473
open scoped Pointwise

theorem upperEval74 {ι k A B : Type} [DecidableEq ι] [CommRing k] [CommRing A]
    [CommRing B] [DecidableEq (MvPolynomial ι k)] (j : ι)
    (q : MvPolynomial {a : ι // a ≠ j} k →+* A)
    (K J : Ideal (MvPolynomial ι k)) (L : MvPolynomial ι k)
    (g : Finset (MvPolynomial ι k)) (N D r : ℕ)
    (gen : Ideal.span (↑g : Set (MvPolynomial ι k)) = K)
    (deg : ∀ a ∈ g ^ (2 * N), ∃ d ≤ D, a.IsHomogeneous d)
    (test : ∀ a : MvPolynomial ι k, a.IsHomogeneous D →
      a ∈ K ^ (2 * N) → a ∈ Ideal.span {L} ⊔ J)
    (ρ : A →+* B) (hs : Function.Surjective ρ)
    (hk : RingHom.ker ρ = Ideal.map q (Ideal.map (dehom11 k j) J)) :
    (Ideal.map ρ (Ideal.map q (Ideal.map (dehom11 k j) K))) ^ (2 * N * r) ≤
      (Ideal.map ρ (Ideal.span {q (dehom11 k j L)})) ^ r := by
  have hp : (q.comp (dehom11 k j)) (MvPolynomial.X j) = 1 := by
    rw [RingHom.comp_apply, dehom11_pivot, map_one]
  rw [Ideal.map_map] at hk
  have hu := (upperLayers67 j (q.comp (dehom11 k j)) hp K J L g N D r
    gen deg test ρ hs hk).1
  simpa only [Ideal.map_map, RingHom.comp_apply] using hu


end Cartier473

