import HighChart12
import Join09
import Colon12

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem joinHigh12 {D X P S : Scheme.{0}} (f : X ⟶ S) [Smooth f]
    [AlgebraicGeometry.IsIntegral S] (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i]
    (N : ℕ) (hN : 0 < N) {ι : Type} [Finite ι] [DecidableEq ι] (V : ι → P.affineOpens)
    (cover : ∀ y : P, ∃ j, y ∈ (V j).1)
    (H : P.IdealSheafData) (h : ∀ j, Γ(P, (V j).1))
    (eqs : ∀ j, H.ideal (V j) = Ideal.span {h j})
    [NoetherianSpace X] {k : Type} [Field k]
    (K J : Ideal (MvPolynomial ι k)) (L : MvPolynomial ι k) (cutoff : ℕ)
    (gK : ∀ a ∈ K ^ (2 * N) ⊔ J, ∀ n : ℕ,
      MvPolynomial.homogeneousComponent n a ∈ K ^ (2 * N) ⊔ J)
    (gL : ∀ a ∈ Ideal.span {L} ⊔ J, ∀ n : ℕ,
      MvPolynomial.homogeneousComponent n a ∈ Ideal.span {L} ⊔ J)
    (test : ∀ n ≥ cutoff, ∀ a : MvPolynomial ι k, a.IsHomogeneous n →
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
  let U := fun j => cover06 i (V j)
  let r := fun j => (i.appLE (V j).1 (U j).1 le_rfl).hom
  have hc : ∀ j, {z : Γ(P, (V j).1) | h j * z ∈ RingHom.ker (r j)} =
      (RingHom.ker (r j) : Set Γ(P, (V j).1)) := by
    intro j
    have e : RingHom.ker (r j) = i.ker.ideal (V j) := closed_appLE_ker i (V j)
    rw [e]
    exact colon j
  have avoids := colon_avoids12 (H.comap i) U (cover06_covers i V cover) r
    (fun j => closed_appLE_surjective i (V j)) h
    (fun j => H.cartier473_pull_span i (V j) (U j) le_rfl (h j) (eqs j)) hc
  apply join09 f d i N hN V cover H h eqs avoids
  intro j
  have e := congrArg (Ideal.map (q j))
    (highChartEq12 _ _ j cutoff gK gL test)
  simpa only [Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Set.image_singleton,
    eqK j, eqJ j, eqL j] using e

end Cartier473


