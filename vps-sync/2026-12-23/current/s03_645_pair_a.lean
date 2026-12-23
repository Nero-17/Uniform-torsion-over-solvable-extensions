import Mathlib

namespace Q473.Pair645A

variable {E : Type*} [Field E]

def act (a b c d : E) (x : E × E) : E × E :=
  (a*x.1 + b*x.2, c*x.1 + d*x.2)

def conjVec (σ : E ≃+* E) (x : E × E) : E × E := (σ x.1, σ x.2)

def pair (σ : E ≃+* E) (x y : E × E) : E :=
  let z := x.1*y.2 - x.2*y.1
  z + σ z

-- The entries of σ(adj B) are σ d, -σ b, -σ c, σ a.
theorem adjoint (σ : E ≃+* E) (inv : Function.Involutive σ)
    (a b c d : E) (x y : E × E) :
    pair σ (act a b c d (conjVec σ x)) y =
    pair σ x (act (σ d) (-(σ b)) (-(σ c)) (σ a) (conjVec σ y)) := by
  have hinv : ∀ z, σ (σ z) = z := inv
  simp only [pair, act, conjVec, map_sub, map_add, map_mul, map_neg, hinv]
  ring

theorem linear_block (σ : E ≃+* E) (a b c : E) (x y : E × E) :
    pair σ (act a b c (-a) x) y + pair σ x (act a b c (-a) y) = 0 := by
  simp only [pair, act, map_sub, map_add, map_mul, map_neg]
  ring

-- a,b,c include the base-field scaling. w includes the scaled ω term.
theorem semilinear_block (σ : E ≃+* E) (inv : Function.Involutive σ)
    (a b c w : E) (ha : σ a = a) (hb : σ b = b) (hc : σ c = c)
    (hw : σ w = -w) (x y : E × E) :
    pair σ (act (a+w) b c (-a+w) (conjVec σ x)) y +
    pair σ x (act (a+w) b c (-a+w) (conjVec σ y)) = 0 := by
  have hinv : ∀ z, σ (σ z) = z := inv
  simp only [pair, act, conjVec, map_sub, map_add, map_mul, map_neg, hinv,
    ha, hb, hc, hw]
  ring

end Q473.Pair645A
