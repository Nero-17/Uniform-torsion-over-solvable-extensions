import TowerEnd24Count

namespace Q473Plus.Effect.RankTables

variable (Hit : ℕ → ℕ → ℕ → Prop) [∀ m d, DecidablePred (Hit m d)]
    (cost : ℕ → ℕ → ℕ → ℕ) (existsHit : ∀ m d, ∃ n, Hit m d n)

noncomputable def tower24_first_count (m d : ℕ) : ℕ :=
  cost m d (Nat.find (existsHit m d))

include existsHit in
theorem tower24_first_cost_eq (m d n : ℕ) (hit : Hit m d n)
    (first : ∀ j < n, ¬ Hit m d j) :
    cost m d n = tower24_first_count Hit cost existsHit m d := by
  have eq : n = Nat.find (existsHit m d) := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => first _ h (Nat.find_spec (existsHit m d)))
    · exact Nat.find_min' (existsHit m d) hit
  exact congrArg (cost m d) eq

theorem tower24_first_budget (m d : ℕ) :
    ∀ n, Hit m d n → (∀ j < n, ¬ Hit m d j) →
      cost m d n ≤ tower24_first_count Hit cost existsHit m d := by
  intro n hit first
  exact (tower24_first_cost_eq Hit cost existsHit m d n hit first).le

include existsHit in
theorem tower24_first_cost_unique (m d : ℕ) :
    ∃! b : ℕ, ∃ n, Hit m d n ∧ (∀ j < n, ¬ Hit m d j) ∧ cost m d n = b := by
  let ex := existsHit m d
  refine ⟨cost m d (Nat.find ex), ⟨Nat.find ex, Nat.find_spec ex, ?_, rfl⟩, ?_⟩
  · exact fun _ h => Nat.find_min ex h
  · rintro b ⟨n, hit, first, rfl⟩
    exact tower24_first_cost_eq Hit cost existsHit m d n hit first

#print axioms tower24_first_budget
#print axioms tower24_first_cost_unique
end Q473Plus.Effect.RankTables
