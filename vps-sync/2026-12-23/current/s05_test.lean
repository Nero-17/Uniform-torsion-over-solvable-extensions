import Mathlib

namespace Q473.CE74.RegularTrace1506

variable {A : Type*} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]

/-- The representation is the rational algebra itself, not a homology module. -/
def passes (A : Type*) [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A] : Prop :=
  ∀ x : A, (∀ y : A, LinearMap.trace ℚ A (Algebra.lmul ℚ A (x * y)) = 0) → x = 0

/-- Complete reducibility supplies a right-module projection onto xA.
Its value at one generates xA and is idempotent. -/
theorem retain
    (split : ∀ x : A, ∃ p : A → A, (∀ a b, p (a * b) = p a * b) ∧
      (∀ a, ∃ b, p a = x * b) ∧ (∀ b, p (x * b) = x * b)) :
    passes A := by
  intro x hx
  obtain ⟨p, lin, img, fixp⟩ := split x
  obtain ⟨y, hy⟩ := img 1
  have proj (a : A) : p a = p 1 * a := by simpa using lin 1 a
  have idem : p 1 * p 1 = p 1 := by
    rw [← proj (p 1), hy, fixp]
  have he : IsIdempotentElem (Algebra.lmul ℚ A (p 1)) := by
    change Algebra.lmul ℚ A (p 1) * Algebra.lmul ℚ A (p 1) = _
    rw [← map_mul, idem]
  have ht := hx y
  rw [← hy] at ht
  have hz := (LinearMap.IsIdempotentElem.trace_eq_zero_iff he).mp ht
  have h1 : p 1 = 0 := by
    have h := LinearMap.congr_fun hz (1 : A)
    change p 1 * 1 = 0 at h
    simpa using h
  have h := fixp 1
  rw [proj, h1, zero_mul, mul_one] at h
  exact h.symm

/-- In the nonsemisimple case take J to be the nonzero Jacobson radical.
Only right absorption and elementwise nilpotence are needed. -/
theorem reject (J : Set A) (nonzero : ∃ x ∈ J, x ≠ 0)
    (absorb : ∀ x ∈ J, ∀ y : A, x * y ∈ J)
    (nil : ∀ x ∈ J, IsNilpotent x) : ¬ passes A := by
  intro test
  obtain ⟨x, hx, hn⟩ := nonzero
  apply hn
  apply test x
  intro y
  have h : IsNilpotent (Algebra.lmul ℚ A (x * y)) :=
    (nil _ (absorb x hx y)).map (Algebra.lmul ℚ A)
  exact isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent h)

end Q473.CE74.RegularTrace1506
