import Mathlib

namespace Q473Plus.Effect.FiniteProof.RationalCode

abbrev Code := (ℕ × ℕ) × ℕ

def value (x : Code) : ℚ := ((x.1.1 : ℚ) - x.1.2) / (x.2 + 1 : ℚ)
def isZero (x : Code) : Bool := decide (x.1.1 = x.1.2)
def neg (x : Code) : Code := ((x.1.2, x.1.1), x.2)
def denominator (x y : Code) := x.2 * y.2 + x.2 + y.2
def add (x y : Code) : Code :=
  ((x.1.1 * (y.2 + 1) + y.1.1 * (x.2 + 1),
    x.1.2 * (y.2 + 1) + y.1.2 * (x.2 + 1)), denominator x y)
def sub (x y : Code) : Code := add x (neg y)
def mul (x y : Code) : Code :=
  ((x.1.1 * y.1.1 + x.1.2 * y.1.2, x.1.1 * y.1.2 + x.1.2 * y.1.1), denominator x y)

theorem isZero_correct (x : Code) : isZero x = true ↔ value x = 0 := by
  have h : (x.2 : ℚ) + 1 ≠ 0 := by positivity
  simp [isZero, value, div_eq_zero_iff, h, sub_eq_zero]

theorem value_neg (x : Code) : value (neg x) = -value x := by
  simp only [value, neg]
  ring

theorem denominator_value (x y : Code) :
    (denominator x y : ℚ) + 1 = ((x.2 : ℚ) + 1) * ((y.2 : ℚ) + 1) := by
  unfold denominator
  push_cast
  ring

theorem value_add (x y : Code) : value (add x y) = value x + value y := by
  simp only [value, add, denominator_value]
  push_cast
  have hx : (x.2 : ℚ) + 1 ≠ 0 := by positivity
  have hy : (y.2 : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem value_sub (x y : Code) : value (sub x y) = value x - value y := by
  rw [sub, value_add, value_neg, sub_eq_add_neg]

theorem value_mul (x y : Code) : value (mul x y) = value x * value y := by
  simp only [value, mul, denominator_value]
  push_cast
  rw [div_mul_div_comm]
  congr 1
  ring

open Primrec

theorem zero_rec : Primrec isZero :=
  (Primrec.eq.comp (fst.comp fst) (snd.comp fst)).decide

theorem neg_rec : Primrec neg :=
  ((snd.comp fst).pair (fst.comp fst)).pair snd

theorem denominator_rec : Primrec₂ denominator :=
  nat_add.comp (nat_add.comp (nat_mul.comp (snd.comp fst) (snd.comp snd))
    (snd.comp fst)) (snd.comp snd)

theorem add_rec : Primrec₂ add := by
  have pos : Primrec (fun x : Code => x.1.1) := fst.comp fst
  have negPart : Primrec (fun x : Code => x.1.2) := snd.comp fst
  have den : Primrec (fun x : Code => x.2 + 1) := Primrec.succ.comp snd
  exact ((nat_add.comp (nat_mul.comp (pos.comp fst) (den.comp snd))
    (nat_mul.comp (pos.comp snd) (den.comp fst))).pair
    (nat_add.comp (nat_mul.comp (negPart.comp fst) (den.comp snd))
    (nat_mul.comp (negPart.comp snd) (den.comp fst)))).pair denominator_rec

theorem sub_rec : Primrec₂ sub := add_rec.comp fst (neg_rec.comp snd)

theorem mul_rec : Primrec₂ mul := by
  have pos : Primrec (fun x : Code => x.1.1) := fst.comp fst
  have negPart : Primrec (fun x : Code => x.1.2) := snd.comp fst
  exact ((nat_add.comp (nat_mul.comp (pos.comp fst) (pos.comp snd))
    (nat_mul.comp (negPart.comp fst) (negPart.comp snd))).pair
    (nat_add.comp (nat_mul.comp (pos.comp fst) (negPart.comp snd))
    (nat_mul.comp (negPart.comp fst) (pos.comp snd)))).pair denominator_rec

#print axioms mul_rec
#print axioms value_mul
end Q473Plus.Effect.FiniteProof.RationalCode
