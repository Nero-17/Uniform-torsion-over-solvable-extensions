import AwayNat76
import Cover25

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473

variable {Y : Scheme.{0}} {m : ℕ}

set_option backward.isDefEq.respectTransparency false in
theorem away_dual_germ77 (f : Y ⟶ projective (Fin m)) (j k : Fin m)
    (V : Y.Opens) (hj : V ≤ f ⁻¹ᵁ coordOpen j) (y : Y) (hy : y ∈ V) :
    (Y.presheaf.germ V y hy).hom ((f.appLE (coordOpen j) V hj).hom (coordRatio k j)) =
      (f.stalkMap y).hom (((projective (Fin m)).presheaf.germ (coordOpen j)
        (f y) (hj hy)).hom (coordRatio k j)) := by
  exact (Y.presheaf.germ_res_apply (homOfLE hj) y hy
    (f.app (coordOpen j) (coordRatio k j))).trans
    (f.germ_stalkMap_apply (coordOpen j) y (hj hy) (coordRatio k j)).symm

set_option backward.isDefEq.respectTransparency false in
theorem away_dual77 (f : Y ⟶ projective (Fin m)) (j k : Fin m)
    (V : Y.Opens) (hj : V ≤ f ⁻¹ᵁ coordOpen j) (hk : V ≤ f ⁻¹ᵁ coordOpen k) :
    (f.appLE (coordOpen k) V hk).hom (coordRatio j k) *
      (f.appLE (coordOpen j) V hj).hom (coordRatio k j) = 1 := by
  apply TopCat.Presheaf.section_ext Y.sheaf V _ _
  intro y hy
  change (Y.presheaf.germ V y hy).hom
    ((f.appLE (coordOpen k) V hk).hom (coordRatio j k) *
     (f.appLE (coordOpen j) V hj).hom (coordRatio k j)) =
    (Y.presheaf.germ V y hy).hom 1
  rw [map_mul, map_one, away_dual_germ77 f k j V hk y hy,
    away_dual_germ77 f j k V hj y hy, ← map_mul]
  have h := ratio_mul (f y) j k j (hk hy) (hj hy)
  rw [coord_pivot25, map_one] at h
  rw [h, map_one]

end Cartier473
