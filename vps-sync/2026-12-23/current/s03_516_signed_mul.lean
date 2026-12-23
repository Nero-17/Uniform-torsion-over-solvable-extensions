import Mathlib

namespace Q473.CE74.Signed516Mul

abbrev Index (n : ℕ) := Fin n ⊕ Fin n

def wt {n : ℕ} : Index n → ℤ
  | .inl i => (i.val : ℤ) + 1
  | .inr i => -((i.val : ℤ) + 1)

variable {p n : ℕ} [Fact p.Prime]

def V (n : ℕ) (x : PadicInt p) (k : ℤ) : Prop :=
  x ≠ 0 → k ≤ (n : ℤ) * (x : Padic p).valuation

def Q (v : ℤ) (X : Matrix (Index n) (Index n) (PadicInt p)) : Prop :=
  ∀ i j, V n (X i j) (v - (wt j - wt i))

private theorem addV {k : ℤ} {x y : PadicInt p} (hx : V n x k) (hy : V n y k) :
    V n (x + y) k := by
  by_cases a : x = 0
  · simpa [a] using hy
  by_cases b : y = 0
  · simpa [b] using hx
  intro h
  have hn : (x : Padic p) + (y : Padic p) ≠ 0 :=
    fun e => h (Subtype.ext e)
  have t := Padic.le_valuation_add hn
  change k ≤ (n : ℤ) * ((x : Padic p) + (y : Padic p)).valuation
  rcases le_total (x : Padic p).valuation (y : Padic p).valuation with hxy | hyx
  · rw [min_eq_left hxy] at t
    exact (hx a).trans (mul_le_mul_of_nonneg_left t (Int.natCast_nonneg n))
  · rw [min_eq_right hyx] at t
    exact (hy b).trans (mul_le_mul_of_nonneg_left t (Int.natCast_nonneg n))

private theorem sumV {ι : Type*} (s : Finset ι) (f : ι → PadicInt p) (k : ℤ)
    (hf : ∀ i, V n (f i) k) : V n (∑ i ∈ s, f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [V]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact addV (hf i) ih

theorem signed_mul (v z : ℤ) (X Y : Matrix (Index n) (Index n) (PadicInt p))
    (hx : Q v X) (hy : Q z Y) : Q (v + z) (X * Y) := by
  intro i j
  rw [Matrix.mul_apply]
  apply sumV
  intro l h
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp h
  have a : (X i l : Padic p) ≠ 0 := fun e => ha (Subtype.ext e)
  have b : (Y l j : Padic p) ≠ 0 := fun e => hb (Subtype.ext e)
  change v + z - (wt j - wt i) ≤ (n : ℤ) *
    ((X i l : Padic p) * (Y l j : Padic p)).valuation
  rw [Padic.valuation_mul a b, mul_add]
  linarith only [hx i l ha, hy l j hb]

end Q473.CE74.Signed516Mul
