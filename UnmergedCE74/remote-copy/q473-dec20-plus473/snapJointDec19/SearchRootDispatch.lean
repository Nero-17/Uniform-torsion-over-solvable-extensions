import SearchRootInput
namespace Q473Plus.Effect.FiniteProof
open SearchProgramRoot Extend19
variable {I α : Type} [Encodable I] (J : I → Type)
  (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (wrap : InputNode J D → α)

def inputDispatch : ℕ → Option α := nativeEntry (wrap ∘ inputChoice J E D)

theorem dispatchInitial (good : α → Prop)
    (hg : ∀ x, good (wrap (inputChoice J E D x))) (i : I) (j : Fin D) :
    ∃ b, inputDispatch J E D wrap (label (i,j)) = some b ∧ good b :=
  nativeInitial (wrap ∘ inputChoice J E D) good hg i j

theorem dispatchEqn {K : Type} [Field K] [CharZero K] [∀ i, Finite (J i)]
    [∀ i, DecidableEq (J i)] (c : ℕ → K) (inner : α → ℕ → Prop)
    (respect : ∀ x m, rootTableOccurs J (scalarValue c) (inputChoice J E D x) m →
      inner (wrap (inputChoice J E D x)) m)
    (n : ℕ) (b : α) (hb : inputDispatch J E D wrap n = some b) (m : ℕ)
    (h : nativeRootOccurs (fun i => (E i).map (decodeEquation c)) D
      inner (.inl n) m) : inner b m := by
  obtain ⟨x,hx,hm⟩ := h
  rw [inputDispatch,nativeEntry,hx,Option.map_some] at hb
  cases Option.some.inj hb
  apply respect x m
  exact inputEqn J E D c n _ (by simp [inputEntry,nativeEntry,hx]) m ⟨x,hx,hm⟩

#print axioms dispatchEqn
end Q473Plus.Effect.FiniteProof
