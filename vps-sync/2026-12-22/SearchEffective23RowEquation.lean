import SearchEffective23RowsUse

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [DecidableEq K] [Encodable K] {n : ℕ} (α : K) (solve : Query K Empty → Bool)
    (ref : SimmonsTowsner Ω)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))

include ref correct in
theorem atlasRowsGeometry23 (index code : ℕ)
    (h : atlasRowsCheck23 α solve n index code = true) :
    ∃ E : Fin n → List (Formula K (Fin n)), atlasDecode α index = some E ∧
      IsIntegral (equationTarget E) ∧ Smooth (equationBase E) ∧ IsProper (equationBase E) ∧
      IsClosedImmersion (prod.lift (equationBase E) (equationCoordinates E)) ∧
      allPatchRelations (equationBase E) (equationCoordinates E) (Equiv.refl _) E := by
  obtain ⟨E, dec, checked⟩ := (atlasRowsCheck_iff23 α solve n index code).mp h
  exact ⟨E, dec, equation_atlas_checked solve ref correct E code checked⟩

include ref correct in
theorem atlasRowsHit23 (index : ℕ) (E : Fin n → List (Formula K (Fin n)))
    (dec : atlasDecode α index = some E)
    (valid : (liveIndices E).Nonempty ∧ ∀ i ∈ liveIndices E,
      ValidJacobianInput (E i) ∧ (chartIdealOver Ω (E i)).IsPrime)
    (glue : Atlas.Query.holds (algebraMap K Ω) (overlapAtlasQuery 1 E) (Empty.elim : Empty → Ω))
    (meet : Atlas.Query.holds (algebraMap K Ω) (pairMeetingQuery 1 E) (Empty.elim : Empty → Ω)) :
    ∃ code, atlasRowsCheck23 α solve n index code = true := by
  obtain ⟨code, checked⟩ := (equation_atlas_check_iff solve ref correct E).mpr ⟨valid, glue, meet⟩
  exact ⟨code, (atlasRowsCheck_iff23 α solve n index code).mpr ⟨E, dec, checked⟩⟩

#print axioms atlasRowsGeometry23
#print axioms atlasRowsHit23
end Q473Plus.Effect.Payload
