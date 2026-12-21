import SamplesScanWords206

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000

theorem scanSharedOrbit207 {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Encodable K] [DecidableEq K]
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    [Encodable (PresentationCode K n)] (fallback D : PresentationCode K n)
    (semantic : Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit D)
      (Empty.elim : Empty → ℂ)) :
    ∃ i, i ≤ Encodable.encode D ∧
      scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit
        (decodeAtlas1113 fallback) (Encodable.encode D + 1) = Option.some i ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        let C := decodeAtlas1113 fallback i
        ∀ (z : Fin n → L) (x : Fin D.1 → L),
          Joint.relation D.2.2.2 (id : K → K) z x →
          ∃! y : Fin C.1 → L, ∀ t : Fin n → L,
            Joint.relation C.2.2.2 (id : K → K) t y ↔
            Joint.relation D.2.2.2 (id : K → K) t x := by
  let solve := fieldDecision decideAtlas α field rep
  have ok : Query.checkOrbit solve 1 valid orbit D = true :=
    (fieldDecision_correct (Ω := ℂ) decideAtlas α field rep decideAtlas_correct
      (Query.orbitSentence 1 valid orbit D)).mpr semantic
  have spec := scanOrbit1113_spec solve 1 valid orbit (decodeAtlas1113 fallback)
    (Encodable.encode D + 1)
  cases hit : scanOrbit1113 solve 1 valid orbit (decodeAtlas1113 fallback)
      (Encodable.encode D + 1) with
  | none =>
    rw [hit] at spec
    apply False.elim
    apply spec (Encodable.encode D) (Nat.lt_succ_self _)
    simpa [decodeAtlas1113] using ok
  | some i =>
    rw [hit] at spec
    refine ⟨i,Nat.le_of_lt_succ spec.1,by first | exact hit | rfl,?_⟩
    intro L _ _ _
    let C := decodeAtlas1113 fallback i
    have correct := fieldDecision_correct (Ω := L) decideAtlas α field rep decideAtlas_correct
    have first := (Query.orbitSentence_spec (id : K → K) 1 valid orbit D
      (Empty.elim : Empty → L)).mp ((correct _).mp ok)
    have nextCheck := (Query.orbitSentence_spec (id : K → K) 1 valid orbit C
      (Empty.elim : Empty → L)).mp ((correct _).mp spec.2.1)
    intro _ z x hx
    obtain ⟨y,hy⟩ := nextCheck.full z (first.source _ _ hx)
    refine ⟨y,?_,?_⟩
    · intro t
      exact ⟨fun h => first.transport _ _ _ hx (nextCheck.fiber _ _ _ hy h),
        fun h => nextCheck.transport _ _ _ hy (first.fiber _ _ _ hx h)⟩
    · intro y' h
      exact nextCheck.single _ _ _ ((h z).mpr hx) hy

#print axioms scanSharedOrbit207
end Q473Plus.Effect.Payload


