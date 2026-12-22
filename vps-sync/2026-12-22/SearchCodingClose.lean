import SearchDecidedExtract

namespace Q473Plus.Effect.FiniteProof
open Machine Payload.GeometricFamily

def codedPostCheck (leaf : BranchPath → ℕ → Bool)
    (gate : BranchPath → ℕ → ℕ → ℕ → Bool) (code : ℕ) : Bool :=
  match Encodable.decode (α := List ℕ × ℕ) code with
  | none => false
  | some out =>
    decide (([], out.2) ∈ post (parseCode (pathVerify leaf gate)) out.1 [])

theorem codedPostCheck_exact (leaf : BranchPath → ℕ → Bool)
    (gate : BranchPath → ℕ → ℕ → ℕ → Bool) (out : List ℕ × ℕ) :
    codedPostCheck leaf gate (Encodable.encode out) = true ↔
      ([], out.2) ∈ post (parseCode (pathVerify leaf gate)) out.1 [] := by
  unfold codedPostCheck
  rw [Encodable.encodek out]
  exact decide_eq_true_iff

def codedPostResult {K : Type} [Field K] (root : Ranked K)
    (leaf : BranchPath → ℕ → Bool) (gate : BranchPath → ℕ → ℕ → ℕ → Bool)
    (finished : ∃ halt : CanPost (parseCode (pathVerify leaf gate)) [],
      Degree.familyBound root.family
        (postBound (parseCode (pathVerify leaf gate)) [] halt)) :
    {code : ℕ // codedPostCheck leaf gate code = true ∧
      ∃ out : List ℕ × ℕ, Encodable.decode code = some out ∧
        Degree.familyBound root.family out.2} :=
  let out := extractPathBound leaf gate root leaf gate
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) finished
  ⟨Encodable.encode out.val, (codedPostCheck_exact leaf gate out.val).mpr out.property.1,
    out.val, Encodable.encodek _, out.property.2⟩

#print axioms codedPostResult

def codedLeafRun (test : ℕ → Bool) (x : BranchPath) (d : ℕ) :=
  test (Encodable.encode (x, d))

def codedGateRun (test : ℕ → Bool) (x : BranchPath) (n i v : ℕ) :=
  test (Encodable.encode (x, n, i, v))

theorem codedPost_of_extract {K : Type} [Field K] (root : Ranked K)
    (leaf : BranchPath → ℕ → Bool) (gate : BranchPath → ℕ → ℕ → ℕ → Bool)
    (extract : ∀ (l : BranchPath → ℕ → Bool) (g : BranchPath → ℕ → ℕ → ℕ → Bool),
      (∀ x d, l x d = leaf x d) → (∀ x n i v, g x n i v = gate x n i v) →
      ∃ out : List ℕ × ℕ,
        ([], out.2) ∈ post (parseCode (pathVerify l g)) out.1 [] ∧
        Degree.familyBound root.family out.2)
    (lt gt : ℕ → Bool)
    (hl : ∀ (x : BranchPath) (d : ℕ), lt (Encodable.encode (x,d)) = leaf x d)
    (hg : ∀ (x : BranchPath) (n i v : ℕ),
      gt (Encodable.encode (x,n,i,v)) = gate x n i v) :
    ∃ code : ℕ, codedPostCheck (codedLeafRun lt) (codedGateRun gt) code = true ∧
      ∃ out : List ℕ × ℕ, Encodable.decode code = some out ∧
        Degree.familyBound root.family out.2 := by
  obtain ⟨out, ok, bound⟩ := extract (codedLeafRun lt) (codedGateRun gt) hl hg
  exact ⟨Encodable.encode out, (codedPostCheck_exact _ _ out).mpr ok,
    out, Encodable.encodek _, bound⟩

#print axioms codedPost_of_extract
end Q473Plus.Effect.FiniteProof
