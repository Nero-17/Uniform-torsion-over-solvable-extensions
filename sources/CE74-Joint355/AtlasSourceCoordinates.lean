import AtlasSourceChartEval
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
theorem sourceCoordinates {U : Scheme.{0}} {I : Type} (x : I → Γ(U,⊤)) :
    ∃ (g : U ⟶ Spec Γ(projective (Option I),coordOpen none)),
      ∀ i, x i ∈ Set.range g.appTop := by
  let y : Option I → Γ(U,⊤) := fun i => i.elim 1 x
  obtain ⟨f,hf⟩ := sourceChartEvaluation y none rfl
  let m := CommRingCat.ofHom f
  let g := U.toSpecΓ ≫ Spec.map m
  refine ⟨g,fun i => ?_⟩
  refine ⟨(Scheme.ΓSpecIso _).inv (coordRatio (some i) none),?_⟩
  have e : (Scheme.ΓSpecIso _).inv ≫ g.appTop = m := by
    unfold g
    rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
  exact (ConcreteCategory.congr_hom e (coordRatio (some i) none)).trans (hf (some i))
#print axioms sourceCoordinates
end Q473Plus.Effect.Payload