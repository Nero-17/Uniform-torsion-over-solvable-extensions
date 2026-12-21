import ProductNatural126
open AlgebraicGeometry CategoryTheory
namespace Cartier473
variable {X Y D : Scheme.{0}} (f : X ⟶ Y) (d : D ⟶ Y)

theorem inverseTrans130 {U V W : Y.Opens} (h : V ≤ U) (k : W ≤ V) :
    restrictInverse126 f h ≫ restrictInverse126 f k = restrictInverse126 f (k.trans h) := by
  unfold restrictInverse126
  rw [← X.presheaf.map_comp]
  rfl

noncomputable def inversePower130 (U : Y.affineOpens) (n : ℕ) :
    Ideal Γ(X, f ⁻¹ᵁ U.1) := (Ideal.map (f.app U.1).hom (d.ker.ideal U)) ^ n

set_option backward.isDefEq.respectTransparency false in
theorem inversePowerMap130 {U V : Y.affineOpens} (h : V ≤ U) (n : ℕ) :
    Ideal.map (restrictInverse126 f (show V.1 ≤ U.1 from h)).hom
      (inversePower130 f d U n) = inversePower130 f d V n := by
  have e := productNatural126 f (show V.1 ≤ U.1 from h)
  rw [fullInverse126, fullInverse126] at e
  have hm : Ideal.map (Y.presheaf.map (homOfLE (show V.1 ≤ U.1 from h)).op).hom
      (d.ker.ideal U) = d.ker.ideal V := d.ker.map_ideal h
  have hc : (restrictInverse126 f (show V.1 ≤ U.1 from h)).hom.comp (f.app U.1).hom =
      (f.app V.1).hom.comp (Y.presheaf.map (homOfLE (show V.1 ≤ U.1 from h)).op).hom :=
    congrArg CommRingCat.Hom.hom e
  unfold inversePower130
  rw [Ideal.map_pow, Ideal.map_map, hc, ← Ideal.map_map, hm]

theorem inversePowerNested130 {U V W : Y.affineOpens} (h : V ≤ U) (k : W ≤ V) (n : ℕ) :
    Ideal.map (restrictInverse126 f (show W.1 ≤ V.1 from k)).hom
      (Ideal.map (restrictInverse126 f (show V.1 ≤ U.1 from h)).hom
        (inversePower130 f d U n)) = inversePower130 f d W n := by
  rw [inversePowerMap130 f d h, inversePowerMap130 f d k]
end Cartier473
