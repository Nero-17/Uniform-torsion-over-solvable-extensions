import SearchPost

namespace Q473Plus.Effect.FiniteProof
open Machine
variable {α : Type} [DecidableEq α] (root : α)
  (parse : ℕ → Option (α × List (Strata α)))

def programPostCheck (code : ℕ) : Bool :=
  match Encodable.decode (α := List ℕ × ℕ) code with
  | none => false
  | some out => decide ((root, out.2) ∈ post parse out.1 [])

theorem programPostCheck_exact (out : List ℕ × ℕ) :
    programPostCheck root parse (Encodable.encode out) = true ↔
      (root, out.2) ∈ post parse out.1 [] := by
  unfold programPostCheck
  rw [Encodable.encodek out]
  exact decide_eq_true_iff

theorem programPostCheck_iff (code : ℕ) :
    programPostCheck root parse code = true ↔
      ∃ out : List ℕ × ℕ, Encodable.decode code = some out ∧
        (root, out.2) ∈ post parse out.1 [] := by
  unfold programPostCheck
  cases h : Encodable.decode (α := List ℕ × ℕ) code with
  | none => simp
  | some out => simp

def programPostDecode (code : ℕ) (ok : programPostCheck root parse code = true) :
    {out : List ℕ × ℕ // Encodable.decode code = some out ∧
      (root, out.2) ∈ post parse out.1 []} :=
  match h : Encodable.decode (α := List ℕ × ℕ) code with
  | none => by
      exfalso
      obtain ⟨out, e, _⟩ := (programPostCheck_iff root parse code).mp ok
      rw [h] at e
      cases e
  | some out => ⟨out, rfl, by
      obtain ⟨v, e, mem⟩ := (programPostCheck_iff root parse code).mp ok
      rw [h] at e
      cases Option.some.inj e
      exact mem⟩

#print axioms programPostDecode
end Q473Plus.Effect.FiniteProof
