import SearchEffective23PolyUse
namespace Q473Plus.Effect.FiniteProof
open Polynomial Payload Atlas

def rationalVector23 (f : Coeff) : List ℚ := f.map fun z => z.1 / (z.2 : ℚ)

theorem rationalVector_decode23 (f : Coeff) :
    vectorPoly23 (rationalVector23 f) = decodeCoeff f := by
  induction f with
  | nil => rfl
  | cons z f ih =>
    change C (z.1 / (z.2 : ℚ)) + X * vectorPoly23 (rationalVector23 f) =
      C (z.1 / (z.2 : ℚ)) + X * decodeCoeff f
    rw [ih]

theorem vectorSolver_actual23 {L : Type} [Field L] [NumberField L] [DecidableEq L]
    (α : L) (f : Coeff) (rep : Payload.Represents f α) :
    fieldDecision decideAtlas α f rep =
      canonicalSolver23 (vectorCode23 (rationalVector23 f))
        (fun x => vectorCode23 (rationalVector23 (Payload.encode α rep.2 x).val)) := by
  refine vectorSolver23 α f rep (rationalVector23 f) ((rationalVector_decode23 f).trans rep.1)
    (fun x => rationalVector23 (Payload.encode α rep.2 x).val) ?_
  intro x
  rw [rationalVector_decode23,decode_value]
  exact (Payload.encode α rep.2 x).property

#print axioms rationalVector_decode23
#print axioms vectorSolver_actual23
end Q473Plus.Effect.FiniteProof
