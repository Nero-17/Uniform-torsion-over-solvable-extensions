import CommonNativeEntry
namespace Q473Plus.Effect.FiniteProof
open Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {K I α : Type} [Field K] [CharZero K] [Encodable I] [Fintype I]
    {J : I → Type} [∀ i, Finite (J i)]
    (E : ∀ i, List (MvPolynomial (J i) K)) (D : ℕ)
    (inner : α → ℕ → Prop) [DecidableEq α] [Encodable α]
    (entry : ℕ → Option α) (test : α → Instruction (ℕ ⊕ α) → ℕ → Bool)

theorem enteredCount (l : List I) (allI : ∀ i, i ∈ l)
    (good : α → Prop) (rank : α → ℕ × ℕ)
    (step : ∀ b, good b → Preparation (rootCheck entry test) (entryGood entry good)
      (entryRank entry rank) (rank b) (.inr b))
    (initial : ∀ (i : I) (j : Fin D), ∃ b, entry (label (i,j)) = some b ∧ good b)
    (eqn : ∀ n b, entry n = some b → ∀ m, nativeRootOccurs E D inner (.inl n) m → inner b m)
    (sound : ∀ a u t, test a u t = true → ∀ m, inner a m →
      sampleCheck (nativeRootOccurs E D inner) m u)
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    (hd : Module.finrank K L ≤ D) {Y : Type}
    (chart : (Σ i, points {p | p ∈ E i} L) → Y) (cover : Function.Surjective chart) :
    let start : ∀ x ∈ (labels l D).map (Sum.inl : ℕ → ℕ ⊕ α), entryGood entry good x := by
      intro x hx
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
      obtain ⟨i,_,j,rfl⟩ := (mem_labels_iff l).mp hn
      exact initial i j
    Finite Y ∧ Nat.card Y ≤ batchProgramBound (batchRoot (I := I) Sum.inl D) D
      (post (parseCode (rootCheck entry test))
        (preparationBatchTicket _ _ _ (entryStep entry test good rank step)
          ((labels l D).map Sum.inl) start).val []) := by
  exact nativeRootCount E D inner l allI (rootCheck entry test) (entryGood entry good)
    (entryRank entry rank) (entryStep entry test good rank step) initial
    (rootSafe E D inner entry test eqn sound) hd chart cover
#print axioms enteredCount
end Q473Plus.Effect.FiniteProof