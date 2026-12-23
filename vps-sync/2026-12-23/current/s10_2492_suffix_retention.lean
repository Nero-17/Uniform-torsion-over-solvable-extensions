import Mathlib

namespace Q473.CE74.Subdivision

theorem suffix_retention {Stratum Direction : Type*} {n : ℕ}
    (tag : Fin n → Stratum) (ray : Fin n → Direction)
    (stages : ℕ → Stratum → Set (Set Direction))
    (regular : Stratum → Set (Set Direction))
    (retains : ∀ k < n, ∀ s d, ({d} : Set Direction) ∈ stages k s →
      ({d} : Set Direction) ∈ stages (k + 1) s)
    (inserted : ∀ i : Fin n, ({ray i} : Set Direction) ∈ stages (i.val + 1) (tag i))
    (last : ∀ s d, ({d} : Set Direction) ∈ stages n s →
      ({d} : Set Direction) ∈ regular s) :
    ∀ i : Fin n, ({ray i} : Set Direction) ∈ regular (tag i) := by
  intro i
  apply last
  have suffix : ∀ k : ℕ, i.val + 1 ≤ k → k ≤ n →
      ({ray i} : Set Direction) ∈ stages k (tag i) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => inserted i
    | succ k _ ih =>
      intro h
      exact retains k h _ _ (ih (Nat.le_of_succ_le h))
  exact suffix n i.isLt le_rfl

end Q473.CE74.Subdivision
