import SearchEffective23Syntax
import SearchQE
namespace Q473Plus.Effect.FiniteProof
open Payload Payload.GeometricFamily.Ranked.ChildTags Atlas MvPolynomial
set_option maxHeartbeats 2500000
variable {L : Type} [Field L] [NumberField L] [DecidableEq L]
    (decideCode : Coeff → Query Coeff Empty → Bool)
    (α : L) (field : Coeff) (rep : Payload.Represents field α)

theorem fieldDecision_representatives23 (qe : QEAnswers decideCode)
    (encode : L → Coeff) (value : ∀ x, Payload.value α (encode x) = x)
    (q : Query L Empty) :
    fieldDecision decideCode α field rep q =
      decideCode field (q.recode (fun r => .coeff (encode r)) Empty.elim) := by
  have h := fieldDecision_correct (Ω := AlgebraicClosure L) decideCode α field rep qe q
  have h' := qe (Ω := AlgebraicClosure L) α field rep
    (q.recode (fun r => .coeff (encode r)) Empty.elim)
  have hp (r : L) :
      aeval (Empty.elim : Empty → AlgebraicClosure L)
        ((Formula.coeff (encode r) : Formula Coeff Empty).poly (Payload.value α)) =
          algebraMap L (AlgebraicClosure L) (id r) := by
    simp only [Formula.poly, aeval_C, value, id_eq]
  rw [Query.recode_spec (id : L → L) (Payload.value α)
    ((fun r => Formula.coeff (encode r)) : L → Formula Coeff Empty)
    (Empty.elim : Empty → Formula Coeff Empty) (Empty.elim : Empty → AlgebraicClosure L) hp] at h'
  have e := (congrArg (Query.holds (Ω := AlgebraicClosure L) (id : L → L) q)
    (Subsingleton.elim (Empty.elim : Empty → AlgebraicClosure L)
      (fun i => aeval (Empty.elim : Empty → AlgebraicClosure L)
        ((Empty.elim i : Formula Coeff Empty).poly (Payload.value α))))).to_iff
  exact Bool.eq_iff_iff.mpr (h.trans (e.trans h'.symm))

theorem syntaxMapGate_representatives23 [Encodable L] (qe : QEAnswers decideCode)
    (encode : L → Coeff) (value : ∀ x, Payload.value α (encode x) = x)
    {d p : ℕ} (eqs : List (Formula L (Fin d))) (F : List (Formula L (Fin p)))
    (ok : HasPresentation F) (G : Fin d → Formula L (Fin p)) (q : Formula L (Fin d)) :
    syntaxMapGate (fieldDecision decideCode α field rep) eqs F ok G q = true ↔
      let solve := fun u : Query L Empty =>
        decideCode field (u.recode (fun r => .coeff (encode r)) Empty.elim)
      (∀ f ∈ eqs, syntaxEquality F ok (f.substitute G) (.coeff 0) = true) ∧
      solve (.some d (Query.rename Sum.inl (.both (patchBase eqs) (.atom (.neg (.zero q)))))) = true ∧
      solve (.all d (Query.rename Sum.inl (.imp (patchBase eqs)
        (.imp (.atom (.neg (.zero q))) (projectedChart F G))))) = true := by
  rw [funext (fieldDecision_representatives23 decideCode α field rep qe encode value)]
  exact syntaxMapGate_checks23 _ eqs F ok G q

#print axioms fieldDecision_representatives23
#print axioms syntaxMapGate_representatives23
end Q473Plus.Effect.FiniteProof
