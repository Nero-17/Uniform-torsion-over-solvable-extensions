import AtlasSourceIntegral
import AtlasSection27Geo
import AtlasSection25PivotRaw
import AtlasSection25Raw
import AtlasSection24Values
import AtlasSection22Values
import AtlasSection22Fractions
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
theorem sectionSpecializeGeometricTarget27 [Algebra K ℂ] {c b r p m : ℕ}
    (T : Fin b → List (Formula K (Fin b ⊕ Fin c))) (j : Fin b)
    (G : Fin b → Fin b → Formula K (Fin b ⊕ Fin c))
    (B : ∀ j, Fin (T j).length → Fin (T j).length → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (D : ∀ j, Fin b → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (test : SectionTest21 K r p m c) (code : CrossCode22 K r p c)
    (S N : Fin r → Fin m → Formula K (Fin p ⊕ Fin c))
    (l₀ l₁ : Fin b → Fin c) (k : Fin b)
    (ref : SimmonsTowsner (AlgebraicClosure K))
    (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
    [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin c → L)
    (num : Fin r → Fin p → Formula K (Fin p ⊕ Fin c))
    (den : Fin r → Formula K (Fin p ⊕ Fin c))
    (U V : Fin r → Formula K (Fin p ⊕ Fin c))
    (trans : Transition27 K r p c)
    (ask : ∀ u, Query.holds id (trans.ask (test.E code.i) num den U V u)
      (algebraMap L (AlgebraicClosure K) ∘ y))
    (pivot : Query.holds id (pivotQuery25 (test.E code.i) code.H U V code.D)
      (algebraMap L (AlgebraicClosure K) ∘ y))
    (passP : ∀ u, Query.holds id (fractionQuery23 (test.E code.i) (num u) (den u)
      (test.P u) (code.P u) code.D) (algebraMap L (AlgebraicClosure K) ∘ y))
    (passQ : ∀ u, Query.holds id (fractionQuery23 (test.E code.i) (num u) (den u)
      (test.Q u) (code.Q u) code.D) (algebraMap L (AlgebraicClosure K) ∘ y))
    (detPass : Query.holds id (detQuery22 (test.E code.i) (test.V code.i) S N code.T code.D)
      (algebraMap L (AlgebraicClosure K) ∘ y))
    (joint : Query.holds id
      (.both (.both (markedPair (T j) l₀ l₁ k) (.both (code.query test) test.query))
        (.both (liveJacobianParam T G B D) (projectiveParam T j)))
      (fun u => (y u : AlgebraicClosure K))) :
    let H := fun k => (T k).map (specializeGraphParameter y)
    ∀ [geo : GeometricallyIntegral (equationBase H)],
      letI : IsIntegral (equationTarget H) := GeometricallyIntegral.isIntegral_of_subsingleton (f := equationBase H)
      IsIntegral (equationTarget H) ∧ (
      (∀ [IsProper (equationBase H)]
        [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))],
        code.GeoRaw27 test S N H y num den U V trans) →
      0 < m ∧ topologicalKrullDim (equationTarget H) = m ∧ NegativeSectionProof (equationBase H) m) := by
  classical
  intro H geo
  letI integ : IsIntegral (equationTarget H) := GeometricallyIntegral.isIntegral_of_subsingleton (f := equationBase H)
  refine ⟨integ, ?_⟩
  intro real
  obtain ⟨⟨marks,cross,ok⟩,check⟩ := joint
  obtain ⟨p₀,q₀,ne⟩ := (markedPair_spec (Ω := AlgebraicClosure K) (T j) l₀ l₁ k y).mp marks
  obtain ⟨α,gen⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨field,hf⟩ := Payload.fieldCode α gen _ rfl
  obtain ⟨hj,t,pass⟩ := (certifiedProjective_check T G B D ref (fieldDecision decideAtlas α field hf)
    (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) j y check.1).mp check.2
  obtain ⟨_,smooth,proper,closed,patches⟩ := equation_atlas_checked _ ref
    (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) _ t pass
  obtain ⟨dim,pos,eq⟩ := markedPair_dimension (fieldDecision decideAtlas α field hf) ref
    (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) _ t pass j hj
    (y ∘ l₀) (y ∘ l₁) p₀ q₀ k ne
  obtain ⟨hd,neg⟩ := sectionSpecializeRealizedAtDimension (Ω := AlgebraicClosure K) test y T H
    (fun _ => rfl) patches ok (test.realizes_of_coordinates H y (Ω := AlgebraicClosure K) ok
      (code.coordinates test H y (Ω := AlgebraicClosure K) cross
        (code.toChart test H y (Ω := AlgebraicClosure K) ok
          (code.toFractions test S N H y (Ω := AlgebraicClosure K) detPass
            (code.values25 test S N H y (Ω := AlgebraicClosure K) num den passP passQ
              (code.toRaw25 test S N H y num den U V (Ω := AlgebraicClosure K) pivot
                (code.toPivot27 test S N H y num den U V trans (Ω := AlgebraicClosure K) ask real)))))))
  have same : (dim : WithBot ENat) = (m : WithBot ENat) := eq.symm.trans hd
  have hm : dim = m := by exact_mod_cast same
  exact ⟨hm ▸ pos, hd, neg⟩
#print axioms sectionSpecializeGeometricTarget27
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags




