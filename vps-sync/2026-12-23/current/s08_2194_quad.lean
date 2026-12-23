import Mathlib

namespace Q473.S08Quad

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- Coefficients in increasing degree, central variable modulo t³. -/
structure Jet (A : Type*) where
  c : A
  l : A
  q : A

def prod (a b : Jet A) : Jet A :=
  ⟨a.c * b.c, a.c * b.l + a.l * b.c,
   a.c * b.q + a.l * b.l + a.q * b.c⟩

def half (x : A) : A := (1/2 : ℚ) • x

lemma double_half (x : A) : half x + half x = x := by
  unfold half
  rw [← add_smul]
  norm_num

def expJet (x : A) : Jet A := ⟨1, x, half (x * x)⟩

def commJet (x y : A) : Jet A :=
  prod (prod (prod (expJet x) (expJet y)) (expJet (-x))) (expJet (-y))

/-- For a unit-constant input z, log z = (z-1) - (z-1)²/2 modulo t³. -/
def logJet (z : Jet A) : Jet A :=
  let d : Jet A := ⟨z.c - 1, z.l, z.q⟩
  let s := prod d d
  ⟨d.c - half s.c, d.l - half s.l, d.q - half s.q⟩

theorem comm_coeffs (x y : A) :
    commJet x y = ⟨1, 0, x*y - y*x⟩ := by
  unfold commJet expJet prod
  simp only [one_mul, mul_one, neg_mul_neg, mul_neg, neg_mul]
  congr 1
  · abel
  · simp only [add_mul, neg_mul, mul_neg]
    calc
      _ = (half (x*x) + half (x*x)) + (half (y*y) + half (y*y)) -
          x*x - y*y + (x*y - y*x) := by abel
      _ = _ := by rw [double_half, double_half]; abel

theorem log_comm_coeffs (x y : A) :
    logJet (commJet x y) = ⟨0, 0, x*y - y*x⟩ := by
  rw [comm_coeffs]
  simp [logJet, prod, half]

end Q473.S08Quad
