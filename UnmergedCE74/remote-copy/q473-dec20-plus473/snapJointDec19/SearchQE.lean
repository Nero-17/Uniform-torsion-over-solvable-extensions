import SearchField
import Q473Plus.Effect.QueryRecode

namespace Q473Plus.Effect.FiniteProof
open NumberField CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked.ChildTags Atlas MvPolynomial
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 2500000

/-- Effective ACF decision in §4, on closed sentences with a monic
minimal polynomial and polynomial representatives for all coefficients. -/
def QEAnswers (decideCode : Coeff → Query Coeff Empty → Bool) : Prop :=
  ∀ {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
    (α : L) (field : Coeff), Payload.Represents field α → ∀ q,
    decideCode field q = true ↔ Query.holds (Payload.value α) q (Empty.elim : Empty → Ω)

variable {L Ω : Type} [Field L] [NumberField L] [DecidableEq L]
    [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
    (decideCode : Coeff → Query Coeff Empty → Bool)
    (α : L) (field : Coeff) (rep : Payload.Represents field α)

def fieldDecision (q : Query L Empty) : Bool :=
  decideCode field (q.recode (fun r => .coeff (Payload.encode α rep.2 r).val) Empty.elim)

theorem fieldDecision_correct (qe : QEAnswers decideCode) (q : Query L Empty) :
    fieldDecision decideCode α field rep q = true ↔
      Query.holds id q (Empty.elim : Empty → Ω) := by
  unfold fieldDecision
  rw [qe (Ω := Ω) α field rep]
  have hp (r : L) :
      aeval (Empty.elim : Empty → Ω)
        ((Formula.coeff (Payload.encode α rep.2 r).val : Formula Coeff Empty).poly (Payload.value α)) =
          algebraMap L Ω (id r) := by
    simp only [Formula.poly,aeval_C,(Payload.encode α rep.2 r).property,id_eq]
  rw [Query.recode_spec (id : L → L) (Payload.value α) ((fun r => Formula.coeff (Payload.encode α rep.2 r).val) : L → Formula Coeff Empty) (Empty.elim : Empty → Formula Coeff Empty) (Empty.elim : Empty → Ω) hp]
  exact (congrArg (Query.holds (Ω := Ω) (id : L → L) q) (Subsingleton.elim _ _)).to_iff

variable {K : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
  [Algebra K Ω] [Algebra K L] [FiniteDimensional K L] [Encodable L]
  (solvers : primeSolverReference)
  {m z : ℕ} (w : Fin m → L) (hw : Algebra.adjoin K (Set.range w) = ⊤)
  (F : List (Formula K (Fin m))) (hF : relations w F)
  (basis : Module.Basis (Fin z) ℤ (𝓞 L)) (v : Fin z → L) (hv : ∀ i, v i = (basis i : L))
  (empty : ∀ {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)

noncomputable def atlasFromCodes (qe : QEAnswers decideCode) :
    AtlasField K Ω (uniformLogMachine (uniformLogReference_of_prime solvers)).solver := by
  let p := fieldPresentation v basis hv
  exact fieldOfBasis (uniformLogMachine (uniformLogReference_of_prime solvers)) L
    w hw F hF basis v hv (fieldDecision decideCode p.1 p.2.val p.2.property)
    (fieldDecision_correct decideCode p.1 p.2.val p.2.property qe) empty

#print axioms fieldDecision_correct
#print axioms atlasFromCodes
end Q473Plus.Effect.FiniteProof

