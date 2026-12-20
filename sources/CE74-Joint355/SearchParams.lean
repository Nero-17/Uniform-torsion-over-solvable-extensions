import SearchNumberAtlas
import CommonProjective
namespace Q473Plus.Effect.FiniteProof
open Atlas Payload
variable {K L Ω : Type} [Field K] [Field L] [NumberField L] [DecidableEq L]
    [Field Ω] [IsAlgClosed Ω] [Algebra K L] [Algebra K Ω] [Algebra L Ω]
    [IsScalarTower K L Ω] {c : ℕ}

def closeParams (z : Fin c → L) (q : Query K (Fin c)) : Query L Empty :=
  q.recode (fun k => .coeff (algebraMap K L k)) (fun i => .coeff (z i))

theorem closeParams_spec (α : L) (field : Coeff) (rep : Payload.Represents field α)
    (z : Fin c → L) (q : Query K (Fin c)) :
    fieldDecision decideAtlas α field rep (closeParams z q) = true ↔
      Query.holds id q (algebraMap L Ω ∘ z) := by
  rw [fieldDecision_correct decideAtlas α field rep decideAtlas_correct (Ω := Ω)]
  have hp (k : K) : MvPolynomial.aeval (Empty.elim : Empty → Ω)
      ((Formula.coeff (algebraMap K L k) : Formula L Empty).poly id) = algebraMap K Ω (id k) := by
    simp [Formula.poly,IsScalarTower.algebraMap_apply K L Ω k]
  unfold closeParams
  rw [Query.recode_spec (id : K → K) (id : L → L) (fun k => Formula.coeff (algebraMap K L k))
    (fun i => Formula.coeff (z i)) (Empty.elim : Empty → Ω) hp]
  simp only [Formula.poly,MvPolynomial.aeval_C,id_eq,Function.comp_def]
#print axioms closeParams_spec
end Q473Plus.Effect.FiniteProof
