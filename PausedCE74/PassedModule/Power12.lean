import Cartier473Hyperplane

open AlgebraicGeometry CategoryTheory

namespace Cartier473

variable {X Y Z : Scheme.{0}}

set_option backward.isDefEq.respectTransparency false in
theorem power12_sections (f : Y ⟶ X) (U : X.affineOpens) (V : Y.affineOpens)
    (hv : V.1 ≤ f ⁻¹ᵁ U.1) (I : X.IdealSheafData)
    (h : Γ(X, U.1)) (n : ℕ) (hp : (I ^ n).ideal U = Ideal.span {h}) :
    (Ideal.map (f.appLE U.1 V.1 hv).hom (I.ideal U)) ^ n =
      Ideal.span {(f.appLE U.1 V.1 hv).hom h} := by
  change (I.ideal U) ^ n = Ideal.span {h} at hp
  rw [← Ideal.map_pow, hp, Ideal.map_span, Set.image_singleton]

set_option backward.isDefEq.respectTransparency false in
theorem power12_twice (f : Y ⟶ X) (g : Z ⟶ Y)
    (U : X.affineOpens) (V : Y.affineOpens) (W : Z.affineOpens)
    (hv : V.1 ≤ f ⁻¹ᵁ U.1) (hw : W.1 ≤ g ⁻¹ᵁ V.1)
    (I : X.IdealSheafData) (h : Γ(X, U.1)) (n : ℕ)
    (hp : (I ^ n).ideal U = Ideal.span {h}) :
    (Ideal.map (g.appLE V.1 W.1 hw).hom
      (Ideal.map (f.appLE U.1 V.1 hv).hom (I.ideal U))) ^ n =
      Ideal.span {(g.appLE V.1 W.1 hw).hom ((f.appLE U.1 V.1 hv).hom h)} := by
  rw [← Ideal.map_pow, power12_sections f U V hv I h n hp,
    Ideal.map_span, Set.image_singleton]

set_option backward.isDefEq.respectTransparency false in
theorem power12_composite (f : Y ⟶ X) (g : Z ⟶ Y)
    (U : X.affineOpens) (V : Y.affineOpens) (W : Z.affineOpens)
    (hv : V.1 ≤ f ⁻¹ᵁ U.1) (hw : W.1 ≤ g ⁻¹ᵁ V.1)
    (I : X.IdealSheafData) (h : Γ(X, U.1)) (n : ℕ)
    (hp : (I ^ n).ideal U = Ideal.span {h}) :
    (Ideal.map ((g.appLE V.1 W.1 hw).hom.comp (f.appLE U.1 V.1 hv).hom)
      (I.ideal U)) ^ n =
      Ideal.span {(g.appLE V.1 W.1 hw).hom ((f.appLE U.1 V.1 hv).hom h)} := by
  have e := power12_twice f g U V W hv hw I h n hp
  rw [Ideal.map_map] at e
  exact e

end Cartier473
