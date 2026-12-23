import Mathlib

namespace Q473.CE74.Tables1529

variable {Table : Type*}

/-- The per-dimension Coleman lists may contain repetitions. -/
def tables (coleman : ℕ → ℕ → List Table) (zeroTable : Table)
    (g d : ℕ) : List Table :=
  zeroTable :: (List.range (16*g)).flatMap (fun i => coleman (i+1) d)

theorem mem_tables (coleman : ℕ → ℕ → List Table) (zeroTable t : Table)
    (g d : ℕ) :
    t ∈ tables coleman zeroTable g d ↔
      t = zeroTable ∨ ∃ n, 0 < n ∧ n ≤ 16*g ∧ t ∈ coleman n d := by
  rw [tables, List.mem_cons, List.mem_flatMap]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨i, hi, ht⟩
    exact ⟨i+1, Nat.succ_pos i, List.mem_range.mp hi, ht⟩
  · rintro ⟨n, hn, hbound, ht⟩
    cases n with
    | zero => omega
    | succ i => exact ⟨i, List.mem_range.mpr hbound, ht⟩

theorem covers {A : Type*} (dim degree : A → ℕ)
    (represents : Table → A → Prop)
    (coleman : ℕ → ℕ → List Table) (zeroTable : Table) (g d : ℕ)
    (zero_case : ∀ X, dim X = 0 → represents zeroTable X)
    (positive_case : ∀ n, 0 < n → ∀ X, dim X = n → degree X ≤ d →
      ∃ t ∈ coleman n d, represents t X)
    (X : A) (hdim : dim X ≤ 16*g) (hdegree : degree X ≤ d) :
    ∃ t ∈ tables coleman zeroTable g d, represents t X := by
  by_cases hz : dim X = 0
  · exact ⟨zeroTable, (mem_tables _ _ _ _ _).mpr (Or.inl rfl), zero_case X hz⟩
  · have hp := Nat.pos_of_ne_zero hz
    obtain ⟨t, ht, hrep⟩ := positive_case (dim X) hp X rfl hdegree
    exact ⟨t, (mem_tables _ _ _ _ _).mpr (Or.inr ⟨dim X, hp, hdim, ht⟩), hrep⟩

end Q473.CE74.Tables1529
