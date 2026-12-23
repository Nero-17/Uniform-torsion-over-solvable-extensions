import s05_regtrace_radical
import s05_regtrace_split

namespace Q473.CE74.RegularTrace1506

variable {A : Type*} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]

theorem generalizedInverse_iff_semisimple :
    (∀ x : A, ∃ y : A, x * y * x = x) ↔ IsSemisimpleRing A := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨⟨x, hx, hne⟩, hmul, hnil⟩ := radical_for_reject hn
    obtain ⟨y, hy⟩ := h x
    obtain ⟨n, hz⟩ := hnil (x * y) (hmul x hx y)
    have hfix (k : ℕ) : (x * y) ^ k * x = x := by
      induction k with
      | zero => rw [pow_zero, one_mul]
      | succ k ih => rw [pow_succ, mul_assoc, hy, ih]
    apply hne
    exact (hfix n).symm.trans (by rw [hz, zero_mul])
  · intro hs x
    letI : IsSemisimpleRing A := hs
    obtain ⟨p, hp, hr, hf⟩ := principalRightSplit x
    obtain ⟨y, hy⟩ := hr 1
    refine ⟨y, ?_⟩
    rw [← hy, ← hp, one_mul]
    simpa only [mul_one] using hf 1

theorem principalRightSplit_of_generalizedInverse
    (h : ∀ x : A, ∃ y : A, x * y * x = x) :
    ∀ x : A, ∃ p : A → A, (∀ a b, p (a * b) = p a * b) ∧
      (∀ a, ∃ b, p a = x * b) ∧ (∀ b, p (x * b) = x * b) := by
  letI : IsSemisimpleRing A := generalizedInverse_iff_semisimple.mp h
  exact principalRightSplit

end Q473.CE74.RegularTrace1506
