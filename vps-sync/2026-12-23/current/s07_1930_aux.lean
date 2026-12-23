import Mathlib

namespace Q473.Quot1930

-- T and U are the Tate modules of the power and its fixed quotient.
-- red is reduction at level one. The two maps mT,mU are multiplication by ℓ.
theorem quotient_exact_column
    {T U V Iso Block Col : Type*} {r : ℕ}
    (W : Set V) (red : T → V) (q : T → U) (mT : T → T) (mU : U → U)
    (cancel : Function.Injective mT)
    (kernel : ∀ t, red t ∈ W ↔ ∃ u, q t = mU u)
    (redOnto : Function.Surjective red)
    (dual : ∃ d : U → T, (∀ t, d (q t) = mT t) ∧ (∀ u, q (d u) = mU u))
    (ℓ C : ℕ) (large : C < ℓ) (deg : Iso → ℕ) (tate : Iso → T → U)
    (models : ∃ a, 0 < deg a ∧ deg a ≤ C)
    (onto : ∀ a, ¬ ℓ ∣ deg a → Function.Surjective (tate a))
    (act : Block → V → V)
    (blocks : ∀ (d : U → T), (∀ t, d (q t) = mT t) → (∀ u, q (d u) = mU u) →
      ∀ a, ∃ B, ∀ t, act B (red t) = red (d (tate a t)))
    (combine : Block → Fin r → Col) (rankOne : Col → Prop)
    (column : ∀ B, Set.range (act B) = W → ∃ j, rankOne (combine B j)) :
    ∃ (a : Iso) (d : U → T) (B : Block) (j : Fin r),
      0 < deg a ∧ deg a ≤ C ∧ Function.Surjective (tate a) ∧
      (∀ t, d (q t) = mT t) ∧ (∀ u, q (d u) = mU u) ∧
      (∀ t, act B (red t) = red (d (tate a t))) ∧
      Set.range (act B) = W ∧ rankOne (combine B j) := by
  obtain ⟨a, pos, bound⟩ := models
  have surj := onto a (fun h => (not_le_of_gt (lt_of_le_of_lt bound large))
    (Nat.le_of_dvd pos h))
  obtain ⟨d, left, right⟩ := dual
  obtain ⟨B, block⟩ := blocks d left right a
  have imageEq : Set.range (act B) = W := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨t, rfl⟩ := redOnto x
      rw [block, kernel]
      exact ⟨_, right _⟩
    · intro hv
      obtain ⟨t, rfl⟩ := redOnto v
      obtain ⟨u, hu⟩ := (kernel t).mp hv
      have ht : d u = t := by
        apply cancel
        rw [← left (d u), right, ← hu, left]
      obtain ⟨s, hs⟩ := surj u
      exact ⟨red s, by rw [block, hs, ht]⟩
  obtain ⟨j, hj⟩ := column B imageEq
  exact ⟨a, d, B, j, pos, bound, surj, left, right, block, imageEq, hj⟩

end Q473.Quot1930
