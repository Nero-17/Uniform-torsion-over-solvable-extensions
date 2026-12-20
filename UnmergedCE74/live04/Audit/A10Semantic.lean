import Q473HilbertEnumerate
import Q473HilbertSearchCode

namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree

theorem actualSemanticPresentationA10 {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Encodable K] [DecidableEq K] {n : ℕ} (D : PresentationCode K n)

    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (semantic : Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit D)
      (Empty.elim : Empty → ℂ)) :
    ∃ (α : K) (field : Coeff) (rep : Payload.Represents field α), ∃ i ≤ Encodable.encode D,
      scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit
        (decodeAtlas1113 D) (Encodable.encode D + 1) = Option.some i ∧
      (∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (decodeAtlas1113 D i))
          (Empty.elim : Empty → L)) ∧
      ∀ j < i, Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit
        (decodeAtlas1113 D j) ≠ true := by
  classical
  obtain ⟨α,gen⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨field,rep⟩ := Payload.fieldCode α gen _ rfl
  refine ⟨α,field,rep,?_⟩
  have ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true :=
    (fieldDecision_correct (Ω := ℂ) decideAtlas α field rep decideAtlas_correct
      (Query.orbitSentence 1 valid orbit D)).mpr semantic
  obtain ⟨i, le, hit, accepted, prior⟩ := boundedPresentation1113 D D
    (fieldDecision decideAtlas α field rep) 1 valid orbit ok
  refine ⟨i, le, hit, ?_, prior⟩
  intro L _ _ _
  exact (fieldDecision_correct (Ω := L) decideAtlas α field rep decideAtlas_correct
    (Query.orbitSentence 1 valid orbit (decodeAtlas1113 D i))).mp accepted

end Q473Plus.Effect.Payload

