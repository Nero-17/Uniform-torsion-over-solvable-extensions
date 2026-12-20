import TowerEnd24Budget

namespace Q473Plus.Effect.RankTables

def tower24_scan (P : ℕ → Prop) [DecidablePred P] (ex : ∃ n, P n)
    (i : ℕ) (le : i ≤ Nat.find ex) : {n : ℕ // n = Nat.find ex} :=
  if h : P i then
    ⟨i, Nat.le_antisymm le (Nat.find_min' ex h)⟩
  else
    have lt : i < Nat.find ex :=
      lt_of_le_of_ne le (fun eq => h (eq.symm ▸ Nat.find_spec ex))
    tower24_scan P ex (i + 1) lt
termination_by Nat.find ex - i
decreasing_by omega

variable (Hit : ℕ → ℕ → ℕ → Prop) [∀ m d, DecidablePred (Hit m d)]
    (cost : ℕ → ℕ → ℕ → ℕ) (existsHit : ∀ m d, ∃ n, Hit m d n)

def tower24_run_count (m d : ℕ) : ℕ :=
  cost m d (tower24_scan (Hit m d) (existsHit m d) 0 (Nat.zero_le _)).val

theorem tower24_run_count_eq (m d : ℕ) :
    tower24_run_count Hit cost existsHit m d = tower24_first_count Hit cost existsHit m d :=
  congrArg (cost m d) (tower24_scan (Hit m d) (existsHit m d) 0 (Nat.zero_le _)).property

theorem tower24_run_budget (m d : ℕ) :
    ∀ n, Hit m d n → (∀ j < n, ¬ Hit m d j) →
      cost m d n ≤ tower24_run_count Hit cost existsHit m d := by
  rw [tower24_run_count_eq]
  exact tower24_first_budget Hit cost existsHit m d

#print axioms tower24_run_count_eq
#print axioms tower24_run_budget
end Q473Plus.Effect.RankTables
