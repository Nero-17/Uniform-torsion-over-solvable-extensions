import Q473HilbertGeneratedCoeff

namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19

noncomputable def hilbertGeneratedRows473 {K J : Type} [Field K] [NumberField K]
    [Finite J] (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤) (r : ℕ) :
    Encodable (J × Fin r → K) := by
  classical
  letI : Encodable K := hilbertGeneratedEncodable473 α gen
  exact Encodable.ofCountable _

theorem hilbert_generated_presentations473 {K J : Type} [Field K] [NumberField K]
    [Finite J] (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤) {n r : ℕ}
    (code : (J × Fin r → K) → PresentationCode K n) :
    letI : Encodable (J × Fin r → K) := hilbertGeneratedRows473 α gen r
    ∀ D : PresentationCode K n, D ∈ Set.range code ↔
      ∃ i : ℕ, (Encodable.decode i : Option (J × Fin r → K)).map code = some D := by
  letI : Encodable (J × Fin r → K) := hilbertGeneratedRows473 α gen r
  intro D
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨Encodable.encode x, by simp⟩
  · rintro ⟨i,h⟩
    cases e : (Encodable.decode i : Option (J × Fin r → K)) with
    | none => simp [e] at h
    | some x => exact ⟨x, by simpa [e] using h⟩

theorem hilbert_generated_list_first473 {K J : Type} [Field K] [NumberField K]
    [Finite J] (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤) {r : ℕ}
    (accept : List (J × Fin r → K) → Bool) (xs : List (J × Fin r → K))
    (hit : accept xs = true) :
    letI : Encodable (J × Fin r → K) := hilbertGeneratedRows473 α gen r
    ∃ i ≤ Encodable.encode xs, (∃ ys : List (J × Fin r → K),
      (Encodable.decode i : Option (List (J × Fin r → K))) = some ys ∧ accept ys = true) ∧
      ∀ j < i, hilbertListTest473 accept j = false := by
  letI : Encodable (J × Fin r → K) := hilbertGeneratedRows473 α gen r
  exact (hilbertListFirst473 accept xs hit).2

#print axioms hilbert_generated_presentations473
#print axioms hilbert_generated_list_first473
end Q473Plus.Effect.Payload
