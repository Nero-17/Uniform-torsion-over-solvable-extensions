import SearchProject21Geo
import CommonEncodedStrata
import SearchLift21Complete
namespace Q473Plus.Effect.FiniteProof.Project19
open Atlas Atlas.Query
variable {A C K : Type} [Field K] [DecidableEq A]
def bindChildren (diagram : A → A → List A → C → Diagram K)
    (a b : A) (fs : List A) (c : A × List A × C) : Diagram K :=
  let d := diagram a b fs c.2.2
  if (b,fs) = (c.1,c.2.1) then d else
    {d with base := .both d.base (rowNeg 1 d.base)}

theorem bindChildren_spec (diagram : A → A → List A → C → Diagram K)
    (a b : A) (fs : List A) (c : A × List A × C) :
    (bindChildren diagram a b fs c).tests.Valid fs.length ↔
      (b,fs) = (c.1,c.2.1) ∧ (diagram a b fs c.2.2).tests.Valid fs.length := by
  by_cases h : (b,fs) = (c.1,c.2.1)
  · simp [bindChildren,h]
  · rw [bindChildren, if_neg h]
    refine ⟨fun ok => ?_,fun hv => (h hv.1).elim⟩
    have bad : holds id (.both (diagram a b fs c.2.2).base (rowNeg 1 (diagram a b fs c.2.2).base))
        (Empty.elim : Empty → AlgebraicClosure K) := ok.1
    rw [holds,rowNeg_spec id (1 : K) rfl] at bad
    exact (bad.2 bad.1).elim
#print axioms bindChildren_spec
end Q473Plus.Effect.FiniteProof.Project19
