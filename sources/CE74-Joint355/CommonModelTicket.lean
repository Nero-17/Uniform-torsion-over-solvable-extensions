import CommonHitData
import Q473Plus.Effect.EquationAtlasComplete
import Q473Plus.Effect.FieldCode
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
theorem model_ticket {L Ω : Type} [Field L] [NumberField L] [DecidableEq L] [Encodable L]
    [Field Ω] [Algebra L Ω] [IsAlgClosed Ω] (ref : SimmonsTowsner Ω)
    {b : ℕ} (H : Fin b → List (Formula L (Fin b)))
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L))
    (g : X ⟶ projective (Fin b)) [IsClosedImmersion (prod.lift π g)]
    [Smooth π] [GeometricallyIrreducible π]
    (r : allPatchRelations π g (Equiv.refl _) H) (i : Fin b)
    (ne : Nonempty (g ⁻¹ᵁ coordOpen i)) :
    ∃ (α : L) (field : Coeff) (rep : Payload.Represents field α) (ticket : ℕ),
      equationAtlasCheck (fieldDecision decideAtlas α field rep) H ticket = true ∧ i ∈ liveIndices H := by
  obtain ⟨α,gen⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨f,hf⟩ := Payload.fieldCode α gen _ rfl
  obtain ⟨ticket,ok⟩ := equation_atlas_complete π g (Equiv.refl _) H r
    (fieldDecision decideAtlas α f hf) ref (fieldDecision_correct decideAtlas α f hf decideAtlas_correct)
  exact ⟨α,f,hf,ticket,ok,(liveIndices_spec π g (Equiv.refl _) H r i).mpr ne⟩
#print axioms model_ticket
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
