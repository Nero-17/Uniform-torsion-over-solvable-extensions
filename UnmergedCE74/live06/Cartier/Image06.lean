import Join05
import GermIdeal04
import Cartier473Pull

open AlgebraicGeometry CategoryTheory

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem closedImage06 {D X P : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i]
    (V : P.affineOpens) (U : X.affineOpens) (hu : U.1 ≤ i ⁻¹ᵁ V.1) :
    d.ker.ideal U =
      Ideal.map (i.appLE V.1 U.1 hu).hom ((d ≫ i).ker.ideal V) := by
  exact (congrArg (fun J : X.IdealSheafData => J.ideal U)
    (closed_composite_ker_pull d i)).symm.trans
      ((d ≫ i).ker.cartier473_pull i V U hu)

set_option backward.isDefEq.respectTransparency false in
theorem image06 {D X P : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i]
    (N : ℕ) (hN : 0 < N) {ι : Type*} (U : ι → X.affineOpens)
    (cover : ∀ x : X, ∃ j, x ∈ (U j).1)
    (V : ι → P.affineOpens) (hv : ∀ j, (U j).1 ≤ i ⁻¹ᵁ (V j).1)
    (surj : ∀ j, Function.Surjective (i.appLE (V j).1 (U j).1 (hv j)).hom)
    (h : ∀ j, Γ(P, (V j).1))
    (colon : ∀ j, {z : Γ(P, (V j).1) |
      h j * z ∈ RingHom.ker (i.appLE (V j).1 (U j).1 (hv j)).hom} =
      (RingHom.ker (i.appLE (V j).1 (U j).1 (hv j)).hom : Set Γ(P, (V j).1)))
    (power : ∀ j, ((d ≫ i).ker.ideal (V j)) ^ (2 * N) ⊔
      RingHom.ker (i.appLE (V j).1 (U j).1 (hv j)).hom =
      Ideal.span {h j} ⊔ RingHom.ker (i.appLE (V j).1 (U j).1 (hv j)).hom)
    (x : X) (W : X.affineOpens) (hw : x ∈ W.1) :
    ∃ a : X.presheaf.stalk x,
      Ideal.map (X.presheaf.germ W.1 x hw).hom (d.ker.ideal W) = Ideal.span {a} ∧
      Function.Injective (fun t : X.presheaf.stalk x => a * t) := by
  exact join05 d.ker N hN U cover (R := fun j => Γ(P, (V j).1))
    (fun j => (i.appLE (V j).1 (U j).1 (hv j)).hom) surj
    (fun j => (d ≫ i).ker.ideal (V j)) h
    (fun j => closedImage06 d i (V j) (U j) (hv j)) colon power x W hw

end Cartier473
