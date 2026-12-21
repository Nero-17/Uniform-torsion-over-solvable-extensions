import HilbertRecognize

namespace Q473Plus.Effect.Payload
open Atlas

variable {R : Type} {n : ℕ} (solve : Query R Empty → Bool)
    (one : R) (valid : Query R (Fin n)) (orbit : Query R (Fin n ⊕ Fin n))
    (codes : ℕ → PresentationCode R n)

def scanOrbit1113 : ℕ → Option ℕ
  | 0 => none
  | k + 1 =>
    match scanOrbit1113 k with
    | some i => some i
    | none => if Query.checkOrbit solve one valid orbit (codes k) then some k else none

theorem scanOrbit1113_spec (k : ℕ) :
    match scanOrbit1113 solve one valid orbit codes k with
    | none => ∀ j < k, Query.checkOrbit solve one valid orbit (codes j) ≠ true
    | some i => i < k ∧ Query.checkOrbit solve one valid orbit (codes i) = true ∧
        ∀ j < i, Query.checkOrbit solve one valid orbit (codes j) ≠ true := by
  induction k with
  | zero => simp [scanOrbit1113]
  | succ k ih =>
    rw [scanOrbit1113]
    cases e : scanOrbit1113 solve one valid orbit codes k with
    | some i =>
      rw [e] at ih
      exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩
    | none =>
      rw [e] at ih
      by_cases h : Query.checkOrbit solve one valid orbit (codes k) = true
      · simp only [if_pos h]
        exact ⟨Nat.lt_succ_self k, h, ih⟩
      · simp only [if_neg h]
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | eq
        · exact ih j lt
        · subst j
          exact h

theorem scanOrbit1113_hit (enumerates : Function.Surjective codes)
    (D : PresentationCode R n) (ok : Query.checkOrbit solve one valid orbit D = true) :
    ∃ k i, scanOrbit1113 solve one valid orbit codes k = some i ∧
      Query.checkOrbit solve one valid orbit (codes i) = true ∧
      ∀ j < i, Query.checkOrbit solve one valid orbit (codes j) ≠ true := by
  obtain ⟨m, hm⟩ := enumerates D
  have spec := scanOrbit1113_spec solve one valid orbit codes (m + 1)
  cases e : scanOrbit1113 solve one valid orbit codes (m + 1) with
  | none =>
    rw [e] at spec
    exact False.elim (spec m (Nat.lt_succ_self m) (hm.symm ▸ ok))
  | some i =>
    rw [e] at spec
    exact ⟨m + 1, i, e, spec.2⟩

end Q473Plus.Effect.Payload
