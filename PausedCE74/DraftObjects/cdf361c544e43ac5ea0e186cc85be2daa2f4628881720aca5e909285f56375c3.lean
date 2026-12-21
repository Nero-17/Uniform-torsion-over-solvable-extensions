import AtlasSection21Real
import AtlasSectionDirectNegative19

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 4200

theorem sectionSpecializeRealizedAtDimension
    {K L Ω : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field L] [Field Ω] [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
    [IsAlgClosed Ω] [DecidableEq L] [Encodable L] {b c r p m : ℕ}
    (test : SectionTest21 K r p m c)
    (y : Fin c → L) (S : Fin b → List (Formula K (Fin b ⊕ Fin c)))
    (H : Fin b → List (Formula L (Fin b))) (same : ∀ i, H i = (S i).map (specializeGraphParameter y))
    [IsIntegral (equationTarget H)] [IsProper (equationBase H)]
    [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))]
    (patches : allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H)
    (pass : Query.holds id test.query (algebraMap L Ω ∘ y))
    (real : test.Realizes H y) :
    topologicalKrullDim (equationTarget H) = m ∧ NegativeSectionProof (equationBase H) m := by
  obtain ⟨k, ⟨C⟩⟩ := test.charts H y (Ω := Ω) pass patches real
  refine ⟨?_, negative_direct19 (Ω := Ω) y S H same patches k m C⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, dim, _⟩ := real
  exact dim

#print axioms sectionSpecializeRealizedAtDimension
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
