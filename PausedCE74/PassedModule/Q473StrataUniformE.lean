import AtlasSection22Code
import AtlasSection21Coordinates
import Q473StrataUniformB
import AtlasSectionGeneric19
import AtlasSourceCommonRationalHit
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
theorem sectionSpecializeCrossCodeChecked [Algebra K ℂ] {c b r p m : ℕ}
    (T : Fin b → List (Formula K (Fin b ⊕ Fin c))) (j : Fin b)
    (G : Fin b → Fin b → Formula K (Fin b ⊕ Fin c))
    (B : ∀ j, Fin (T j).length → Fin (T j).length → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (D : ∀ j, Fin b → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (test : SectionTest21 K r p m c) (code : CrossCode22 K r p c)
    (ref : SimmonsTowsner (AlgebraicClosure K))
    (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
    [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin c → L)
    (check : Query.holds id (.both (liveJacobianParam T G B D) (projectiveParam T j))
      (fun u => (y u : AlgebraicClosure K)))
    (cross : Query.holds id (code.query test) (algebraMap L (AlgebraicClosure K) ∘ y)) (ok : Query.holds id test.query (algebraMap L (AlgebraicClosure K) ∘ y)) :
    let H := fun k => (T k).map (specializeGraphParameter y)
    ∀ [inst : IsIntegral (equationTarget H)],
      (∀ [IsProper (equationBase H)]
        [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))],
        code.Chart test H y) →
      topologicalKrullDim (equationTarget H) = m ∧ NegativeSectionProof (equationBase H) m := by
  classical
  intro H integ real
  obtain ⟨α,gen⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨field,hf⟩ := Payload.fieldCode α gen _ rfl
  obtain ⟨hj,t,pass⟩ := (certifiedProjective_check T G B D ref (fieldDecision decideAtlas α field hf)
    (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) j y check.1).mp check.2
  obtain ⟨_,smooth,proper,closed,patches⟩ := equation_atlas_checked _ ref
    (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) _ t pass
  exact sectionSpecializeRealizedAtDimension (Ω := AlgebraicClosure K) test y T H
    (fun _ => rfl) patches ok (test.realizes_of_coordinates H y (Ω := AlgebraicClosure K) ok (code.coordinates test H y (Ω := AlgebraicClosure K) cross real))
#print axioms sectionSpecializeCrossCodeChecked
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags


