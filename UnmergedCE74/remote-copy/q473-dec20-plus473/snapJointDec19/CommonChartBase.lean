import CommonQuotient
import Q473Plus.Effect.EquationAtlasCheck
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
theorem chartBaseMap {L : Type} [Field L] {T : Scheme.{0}}
    (t : T ⟶ Spec (CommRingCat.of L)) {U : T.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ t = Spec.map (CommRingCat.ofHom (baseRing t U)) := by
  change _ = Spec.map ((Scheme.ΓSpecIso (.of L)).inv ≫ t.appTop ≫
    T.presheaf.map (homOfLE le_top).op)
  rw [Spec.map_comp,Spec.map_comp,← hU.fromSpec_toSpecΓ]
  simp only [Category.assoc]
  rw [← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,Category.comp_id]
#print axioms chartBaseMap
end Q473Plus.Effect.Payload
