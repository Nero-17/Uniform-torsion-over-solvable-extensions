import SearchExtend19Prefix

namespace Q473Plus.Effect.FiniteProof.Extend19
variable {α K L : Type} [Field K] [Field L]

abbrev sideField (K L : Type) : Bool → Type
  | false => K
  | true => L

def sideInstance (K L : Type) [Field K] [Field L] :
    ∀ b, Field (sideField K L b)
  | false => (inferInstance : Field K)
  | true => (inferInstance : Field L)

def sideCoeff (c : ℕ → K) (d : ℕ → L) (f : K →+* L) (N : ℕ) :
    ∀ b, ℕ → sideField K L b
  | false => c
  | true => prefixCoeff c d f N

def sideAllowed (side : α → Bool) (N : ℕ) (a b : α) (t : ℕ) : Bool :=
  decide (t ≤ N ∧ (side a = true → side b = true))

theorem sideSafe (c : ℕ → K) (d : ℕ → L) (f : K →+* L) (N : ℕ)
    (side : α → Bool) (a b : α) (t : ℕ) (ok : sideAllowed side N a b t = true) :
    letI := sideInstance K L
    ∃ g : sideField K L (side a) →+* sideField K L (side b),
      ∀ i < t, sideCoeff c d f N (side b) i = g (sideCoeff c d f N (side a) i) := by
  letI := sideInstance K L
  obtain ⟨le,imp⟩ := of_decide_eq_true ok
  cases ha : side a <;> cases hb : side b
  · exact ⟨RingHom.id _,fun _ _ => rfl⟩
  · refine ⟨f,fun i hi => ?_⟩
    exact if_pos (hi.trans_le le)
  · exact False.elim (Bool.false_ne_true (hb.symm.trans (imp ha)))
  · exact ⟨RingHom.id _,fun _ _ => rfl⟩

#print axioms sideSafe
end Q473Plus.Effect.FiniteProof.Extend19
