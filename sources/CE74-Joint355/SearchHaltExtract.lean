import SearchPathEnd

namespace Q473Plus.Effect.FiniteProof
open Machine Payload.GeometricFamily

variable (leaf : BranchPath → ℕ → Bool)
    (gate : BranchPath → ℕ → ℕ → ℕ → Bool)

/-- The executable checks may differ from their geometric specifications.
Only the two executable functions occur in the returned ticket and value. -/
def extractPathBound {K : Type} [Field K] (root : Ranked K)
    (leafSpec : BranchPath → ℕ → Bool)
    (gateSpec : BranchPath → ℕ → ℕ → ℕ → Bool)
    (leaf_ok : ∀ x d, leaf x d = leafSpec x d)
    (gate_ok : ∀ x n i v, gate x n i v = gateSpec x n i v)
    (finished : ∃ halt : CanPost (parseCode (pathVerify leafSpec gateSpec)) [],
      Degree.familyBound root.family
        (postBound (parseCode (pathVerify leafSpec gateSpec)) [] halt)) :
    {out : List ℕ × ℕ //
      ([], out.2) ∈ post (parseCode (pathVerify leaf gate)) out.1 [] ∧
      Degree.familyBound root.family out.2} :=
  let parse := parseCode (pathVerify leaf gate)
  let checked : ∃ h : CanPost parse [], Degree.familyBound root.family (postBound parse [] h) := by
    unfold parse
    rw [show leaf = leafSpec from funext fun x => funext (leaf_ok x),
        show gate = gateSpec from funext fun x => funext fun n =>
          funext fun i => funext (gate_ok x n i)]
    exact finished
  let halt : CanPost parse [] := checked.elim fun h _ => h
  let ticket := postTicket parse [] halt
  ⟨(ticket.val, value [] (post parse ticket.val [])),
    value_mem [] _ ticket.property, by
      change Degree.familyBound root.family (postBound parse [] halt)
      exact checked.elim fun _ bound => bound⟩

#print axioms extractPathBound
end Q473Plus.Effect.FiniteProof
