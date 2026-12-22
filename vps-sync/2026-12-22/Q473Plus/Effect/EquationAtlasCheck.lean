import Q473Plus.Effect.EquationTargetSmooth
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [DecidableEq K] [Encodable K] {n : ℕ} (solve : Query K Empty → Bool)

def equationAtlasCheck (E : Fin n → List (Formula K (Fin n))) (c : ℕ) : Bool :=
  geometricAtlasGate solve E c && solve (overlapAtlasQuery 1 E) && solve (pairMeetingQuery 1 E)

variable (ref : SimmonsTowsner Ω)
  (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
include ref correct in
theorem equation_atlas_check_iff (E : Fin n → List (Formula K (Fin n))) :
    (∃ c, equationAtlasCheck solve E c = true) ↔
      ((liveIndices E).Nonempty ∧ ∀ i ∈ liveIndices E,
        ValidJacobianInput (E i) ∧ (chartIdealOver Ω (E i)).IsPrime) ∧
      Atlas.Query.holds (algebraMap K Ω) (overlapAtlasQuery 1 E) (Empty.elim : Empty → Ω) ∧
      Atlas.Query.holds (algebraMap K Ω) (pairMeetingQuery 1 E) (Empty.elim : Empty → Ω) := by
  have equal (q : Query K Empty) : solve q = true ↔
      Atlas.Query.holds (algebraMap K Ω) q (Empty.elim : Empty → Ω) :=
    (correct q).trans (holds_common_field id (algebraMap K Ω) (Ω := Ω) (fun i => by simp) _ Empty.elim)
  simp only [equationAtlasCheck,Bool.and_eq_true,exists_and_right,
    geometricAtlasGate_iff solve ref correct,equal,and_assoc]

include ref correct in
theorem equation_atlas_checked (E : Fin n → List (Formula K (Fin n))) (c : ℕ)
    (h : equationAtlasCheck solve E c = true) :
    IsIntegral (equationTarget E) ∧ Smooth (equationBase E) ∧ IsProper (equationBase E) ∧
    IsClosedImmersion (prod.lift (equationBase E) (equationCoordinates E)) ∧
    allPatchRelations (equationBase E) (equationCoordinates E) (Equiv.refl _) E := by
  obtain ⟨⟨ne,ok⟩,glue,meet⟩ := (equation_atlas_check_iff solve ref correct E).mp ⟨c,h⟩
  obtain ⟨integ,sm⟩ := equation_target_smooth_integral E glue meet ne ok
  exact ⟨integ,sm,equationBase_proper E,target_closed E,
    equation_target_relations E glue (fun i hi => (ok i hi).2.isRadical)⟩
end Q473Plus.Effect.Payload
