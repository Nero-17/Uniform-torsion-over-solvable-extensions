import Mathlib

namespace Q473.CE74.D6Swap

variable {K A B : Type*} [Field K] [Ring A] [Ring B]
    (tr : A → K) (rankOne : A → Prop) (x : A)

def Normalized (y : A) : Prop :=
  tr (x * y) = 1 ∧ (x * y) * (x * y) = x * y ∧ x * y ≠ 0 ∧ rankOne (x * y)

def Exchange (T : A → A → B) (S : B) (p : A) : Prop :=
  T p 1 * S = S * T 1 p ∧ T 1 p * S = S * T p 1

variable (chooseY : ∃ y, tr (x * y) = 1)
    (normalize : ∀ y, tr (x * y) = 1 →
      (x * y) ^ 2 = x * y ∧ x * y ≠ 0 ∧ rankOne (x * y))
    (T : A → A → B) (S : B)
    (swap : ∀ a, T a 1 * S = S * T 1 a ∧ T 1 a * S = S * T a 1)

include chooseY normalize in
theorem s06_17641 : ∃ y, Normalized tr rankOne x y := by
  obtain ⟨y, hy⟩ := chooseY
  obtain ⟨hi, hn, hr⟩ := normalize y hy
  exact ⟨y, hy, by simpa only [pow_two] using hi, hn, hr⟩

include chooseY normalize swap in
theorem s06_17670 : ∃ y, Normalized tr rankOne x y ∧ Exchange T S (x * y) := by
  obtain ⟨y, hy⟩ := s06_17641 tr rankOne x chooseY normalize
  exact ⟨y, hy, swap (x * y)⟩

include chooseY normalize swap in
theorem s06_17671
    (exclude : ∀ p, p * p = p → tr p = 1 → p ≠ 0 → rankOne p →
      T p 1 * S = S * T 1 p → T 1 p * S = S * T p 1 → False) :
    ∃ y, Normalized tr rankOne x y ∧ Exchange T S (x * y) ∧ False := by
  obtain ⟨y, hy, he⟩ := s06_17670 tr rankOne x chooseY normalize T S swap
  exact ⟨y, hy, he, exclude (x * y) hy.2.1 hy.1 hy.2.2.1 hy.2.2.2 he.1 he.2⟩

end Q473.CE74.D6Swap
