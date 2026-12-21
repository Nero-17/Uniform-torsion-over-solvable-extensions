import Join13
import Finite09
import Join09
import Colon12

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
open scoped Pointwise in
theorem joinProducts13 {D X P S : Scheme.{0}} (f : X ⟶ S) [Smooth f]
    [AlgebraicGeometry.IsIntegral S] (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i]
    (N : ℕ) (hN : 0 < N) {ι : Type} [DecidableEq ι] (V : ι → P.affineOpens)
    (cover : ∀ y : P, ∃ j, y ∈ (V j).1)
    (H : P.IdealSheafData) (h : ∀ j, Γ(P, (V j).1))
    (eqs : ∀ j, H.ideal (V j) = Ideal.span {h j})
    [NoetherianSpace X] {k : Type} [CommRing k]
    (K J : Ideal (MvPolynomial ι k)) (L : MvPolynomial ι k)
    [DecidableEq (MvPolynomial ι k)]
    (g : Finset (MvPolynomial ι k))
    (gen : Ideal.span (↑g : Set (MvPolynomial ι k)) = K)
    (up : ∀ j, ∀ a ∈ g ^ (2 * N), ∃ m : ℕ, MvPolynomial.X j ^ m * a ∈ Ideal.span {L} ⊔ J)
    (down : ∀ j, ∃ m : ℕ, MvPolynomial.X j ^ m * L ∈ K ^ (2 * N) ⊔ J)
    (q : ∀ j, MvPolynomial {r : ι // r ≠ j} k →+* Γ(P, (V j).1))
    (eqK : ∀ j, Ideal.map (q j) (Ideal.map (dehom11 k j) K) = (d ≫ i).ker.ideal (V j))
    (eqJ : ∀ j, Ideal.map (q j) (Ideal.map (dehom11 k j) J) = i.ker.ideal (V j))
    (eqL : ∀ j, q j (dehom11 k j L) = h j)
    (colon : ∀ j, {z : Γ(P, (V j).1) | h j * z ∈ i.ker.ideal (V j)} =
      (i.ker.ideal (V j) : Set Γ(P, (V j).1))) :
    d.ker ^ (2 * N) = H.comap i ∧
    ∀ (x : X) (W : X.affineOpens) (hw : x ∈ W.1),
      ∃ a : X.presheaf.stalk x,
        Ideal.map (X.presheaf.germ W.1 x hw).hom (d.ker.ideal W) = Ideal.span {a} ∧
        Function.Injective (fun t : X.presheaf.stalk x => a * t) := by
  refine joinPure13 f d i N hN V cover H h eqs K J L
    ((↑(g ^ (2 * N)) : Set (MvPolynomial ι k)) ∪ (J : Set (MvPolynomial ι k)))
    ({L} ∪ (J : Set (MvPolynomial ι k))) ?_ ?_ ?_ ?_ q eqK eqJ eqL colon
  · rw [Ideal.span_union, products_span09, gen, Ideal.span_eq]
  · rw [Ideal.span_union, Ideal.span_eq]
  · intro j a ha
    rcases ha with ha | ha
    · exact up j a ha
    · refine ⟨0, ?_⟩
      rw [pow_zero, one_mul]
      exact (show J ≤ Ideal.span {L} ⊔ J from le_sup_right) ha
  · intro j a ha
    rcases ha with ha | ha
    · obtain rfl := Set.mem_singleton_iff.mp ha
      exact down j
    · refine ⟨0, ?_⟩
      rw [pow_zero, one_mul]
      exact (show J ≤ K ^ (2 * N) ⊔ J from le_sup_right) ha

end Cartier473


