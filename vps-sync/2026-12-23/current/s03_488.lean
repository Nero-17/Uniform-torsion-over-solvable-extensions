import Mathlib

namespace Q473.Weight488

-- Integer valuation on nonzero elements (in particular the p-adic valuation).
-- Zero is treated separately, so no choice of its integer value matters.
structure Ord (K : Type*) [Field K] where
  v : K → ℤ
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y
  add : ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (v x) (v y) ≤ v (x+y)
  neg : ∀ x, v (-x) = v x

variable {K : Type*} [Field K] (o : Ord K) {n : ℕ}

def Bound (n : ℕ) (b : ℤ) (x : K) : Prop := x = 0 ∨ b ≤ (n : ℤ)*o.v x

lemma add_bound {b : ℤ} {x y : K} (hx : Bound o n b x) (hy : Bound o n b y) :
    Bound o n b (x+y) := by
  by_cases h : x+y = 0
  · exact Or.inl h
  by_cases h₁ : x = 0
  · simpa [h₁] using hy
  by_cases h₂ : y = 0
  · simpa [h₂] using hx
  right
  have hm := mul_le_mul_of_nonneg_left (o.add x y h₁ h₂ h) (Int.natCast_nonneg n)
  apply le_trans _ hm
  rcases le_total (o.v x) (o.v y) with hxy | hyx
  · rw [min_eq_left hxy]
    exact hx.resolve_left h₁
  · rw [min_eq_right hyx]
    exact hy.resolve_left h₂

-- The shift from zero-based to one-based indices cancels in i-j.
-- Keeping signed inequalities avoids division or rounding at negative weights.
def P (t : ℤ) (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ i j, Bound o n (t + (i.val : ℤ) - j.val) (A i j)

theorem product {t u : ℤ} {A B : Matrix (Fin n) (Fin n) K}
    (ha : P o t A) (hb : P o u B) : P o (t+u) (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  have term (k : Fin n) :
      Bound o n (t+u + (i.val : ℤ) - j.val) (A i k * B k j) := by
    by_cases h : A i k = 0
    · exact Or.inl (by rw [h, zero_mul])
    by_cases g : B k j = 0
    · exact Or.inl (by rw [g, mul_zero])
    right
    rw [o.mul _ _ h g, mul_add]
    linarith [(ha i k).resolve_left h, (hb k j).resolve_left g]
  suffices ∀ s : Finset (Fin n), Bound o n (t+u + (i.val : ℤ) - j.val)
      (∑ k ∈ s, A i k * B k j) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact add_bound o (term k) ih

theorem bracket {t u : ℤ} {A B : Matrix (Fin n) (Fin n) K}
    (ha : P o t A) (hb : P o u B) :
    P o (t+u) (A*B-B*A) ∧ Matrix.trace (A*B-B*A) = 0 := by
  constructor
  · intro i j
    rw [Matrix.sub_apply, sub_eq_add_neg ((A * B) i j) ((B * A) i j)]
    apply add_bound o (product o ha hb i j)
    have h := product o hb ha i j
    rw [add_comm u t] at h
    simpa only [Bound, neg_eq_zero, o.neg] using h
  · rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]

end Q473.Weight488
