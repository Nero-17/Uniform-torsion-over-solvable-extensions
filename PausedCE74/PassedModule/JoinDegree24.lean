import JoinProducts13
import Finite09
import Join09
import Colon12

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
open scoped Pointwise in
theorem joinDegree24 {D X P S : Scheme.{0}} (f : X ⟶ S) [Smooth f]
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
    (D₀ : ℕ)
    (deg : ∀ a ∈ g ^ (2 * N), ∃ d ≤ D₀, a.IsHomogeneous d)
    (linear : L.IsHomogeneous 1) (hD : 1 ≤ D₀)
    (test : ∀ a : MvPolynomial ι k, a.IsHomogeneous D₀ →
      (a ∈ K ^ (2 * N) ⊔ J ↔ a ∈ Ideal.span {L} ⊔ J))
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
  refine joinProducts13 f d i N hN V cover H h eqs K J L g gen ?_ ?_ q eqK eqJ eqL colon
  · intro j
    apply singleDegreeTest13 j D₀ (K ^ (2 * N)) (Ideal.span {L} ⊔ J)
      (↑(g ^ (2 * N)) : Set (MvPolynomial ι k)) (by rw [products_span09, gen]) deg
    intro a ha hm
    exact (test a ha).mp ((show K ^ (2 * N) ≤ K ^ (2 * N) ⊔ J from le_sup_left) hm)
  · intro j
    have e := singleDegreeTest13 j D₀ (Ideal.span {L}) (K ^ (2 * N) ⊔ J)
      {L} rfl (by
        intro a ha
        obtain rfl := Set.mem_singleton_iff.mp ha
        exact ⟨1, hD, linear⟩) (by
        intro a ha hm
        exact (test a ha).mpr ((show Ideal.span {L} ≤ Ideal.span {L} ⊔ J from le_sup_left) hm))
    exact e L (Set.mem_singleton L)

end Cartier473
