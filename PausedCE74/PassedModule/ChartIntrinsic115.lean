import ChartOverlapPower113
import ChartKernel113
open AlgebraicGeometry CategoryTheory
namespace Cartier473
variable {D X P : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i]

set_option backward.isDefEq.respectTransparency false in
theorem intrinsicRestriction115 {U W : P.affineOpens} (h : W ≤ U) (n : ℕ) :
    Ideal.map (P.presheaf.map (homOfLE (show W.1 ≤ U.1 from h)).op).hom
      ((RingHom.ker ((d ≫ i).app U.1).hom) ^ n) =
      ((d ≫ i).ker.ideal W) ^ n := by
  rw [Ideal.map_pow, ← (d ≫ i).ker_apply U]
  exact congrArg (fun J : Ideal Γ(P,W.1) => J ^ n) ((d ≫ i).ker.map_ideal h)

set_option backward.isDefEq.respectTransparency false in
theorem intrinsicCartier115 {U W : P.affineOpens} (h : W ≤ U) (n : ℕ) :
    Ideal.map (i.app W.1).hom
      (Ideal.map (P.presheaf.map (homOfLE (show W.1 ≤ U.1 from h)).op).hom
        ((RingHom.ker ((d ≫ i).app U.1).hom) ^ n)) =
      (RingHom.ker (d.app (i ⁻¹ᵁ W.1)).hom) ^ n := by
  rw [intrinsicRestriction115 d i h, Ideal.map_pow, (d ≫ i).ker_apply W]
  have hc : RingHom.ker ((d ≫ i).app W.1).hom =
      Ideal.comap (i.app W.1).hom (RingHom.ker (d.app (i ⁻¹ᵁ W.1)).hom) := by
    rw [Scheme.Hom.comp_app]
    ext a
    rw [RingHom.mem_ker, Ideal.mem_comap, RingHom.mem_ker]
    rfl
  rw [hc, Ideal.map_comap_of_surjective _ (i.app_surjective W.1 W.2)]

set_option backward.isDefEq.respectTransparency false in
theorem intrinsicRefine115 {U W : P.affineOpens} (h : W ≤ U)
    (V : X.Opens) (hv : V ≤ i ⁻¹ᵁ W.1) (n : ℕ) :
    Ideal.map (i.appLE W.1 V hv).hom
      (Ideal.map (P.presheaf.map (homOfLE (show W.1 ≤ U.1 from h)).op).hom
        ((RingHom.ker ((d ≫ i).app U.1).hom) ^ n)) =
      Ideal.map (X.presheaf.map (homOfLE hv).op).hom
        ((RingHom.ker (d.app (i ⁻¹ᵁ W.1)).hom) ^ n) := by
  have e := congrArg (Ideal.map (X.presheaf.map (homOfLE hv).op).hom)
    (intrinsicCartier115 d i h n)
  rw [Ideal.map_map] at e
  exact e
end Cartier473
