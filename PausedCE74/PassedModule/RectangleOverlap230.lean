import RectangleRefine230
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem rectangleOverlap230 {X D B Y : Scheme.{0}} (d : D ⟶ X)
    (f : X ⟶ B) (q : Y ⟶ B) (W V : X.affineOpens) (hv : V ≤ W) :
    let P : Scheme.{0} := pullback f q
    let g : P ⟶ X := pullback.fst f q
    ∀ (A : P.Opens) (h : A ≤ g ⁻¹ᵁ V.1),
      Ideal.map (g.appLE V.1 A h).hom (d.ker.ideal V) =
        Ideal.map (g.appLE W.1 A (fun _ hx => hv (h hx))).hom (d.ker.ideal W) := by
  intro P g A h
  have sub : V.1 ≤ W.1 := hv
  have eq : X.presheaf.map (homOfLE sub).op ≫ g.appLE V.1 A h =
      g.appLE W.1 A (fun _ hx => sub (h hx)) := by
    unfold Scheme.Hom.appLE
    rw [← Category.assoc, g.naturality, Category.assoc, ← Functor.map_comp]
    rfl
  have he : (g.appLE V.1 A h).hom.comp (X.presheaf.map (homOfLE sub).op).hom =
      (g.appLE W.1 A (fun _ hx => sub (h hx))).hom :=
    congrArg CommRingCat.Hom.hom eq
  have hm : Ideal.map (X.presheaf.map (homOfLE sub).op).hom (d.ker.ideal W) =
      d.ker.ideal V := d.ker.map_ideal hv
  rw [← hm,Ideal.map_map,he]
end Cartier473
