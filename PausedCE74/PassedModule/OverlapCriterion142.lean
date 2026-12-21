import ProductNatural126
open AlgebraicGeometry CategoryTheory
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem overlapCriterion142 {X Y : Scheme.{0}} (f : Y ⟶ X)
    (U V : X.Opens) (a : Γ(X,U)) (b : Γ(X,V)) :
    (X.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op).hom a -
      (X.presheaf.map (homOfLE (show U ⊓ V ≤ V from inf_le_right)).op).hom b ∈
        RingHom.ker (f.app (U ⊓ V)).hom ↔
    (Y.presheaf.map (homOfLE (show (f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V) ≤ f ⁻¹ᵁ U from inf_le_left)).op).hom ((f.app U).hom a) =
    (Y.presheaf.map (homOfLE (show (f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V) ≤ f ⁻¹ᵁ V from inf_le_right)).op).hom ((f.app V).hom b) := by
  rw [RingHom.mem_ker, map_sub, sub_eq_zero]
  have el := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (f.naturality (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op)) a
  have er := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (f.naturality (homOfLE (show U ⊓ V ≤ V from inf_le_right)).op)) b
  exact ⟨fun h => el.symm.trans (h.trans er), fun h => el.trans (h.trans er.symm)⟩

set_option backward.isDefEq.respectTransparency false in
theorem globalPull142 {X Y : Scheme.{0}} (f : Y ⟶ X) (U : X.Opens) (z : Γ(X,⊤)) :
    (Y.presheaf.map (homOfLE (show f ⁻¹ᵁ U ≤ ⊤ from le_top)).op).hom
      ((f.app ⊤).hom z) =
    (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom
      ((X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom z) := by
  rw [fullInverse126]
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (f.naturality (homOfLE (show U ≤ ⊤ from le_top)).op)) z).symm
end Cartier473
