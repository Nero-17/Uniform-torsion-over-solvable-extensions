import Mathlib

namespace Q473Plus.Effect.Payload.HilbertSingle

theorem lift_coeff {L A B : Type} [Field L] [Fintype A] [DecidableEq B]
    (step : A → B) (a : A → L) (b : B) (i : A)
    (hinj : Function.Injective step) (hi : step i = b) :
    (∑ j, if step j = b then a j else 0) = a i := by
  subst b
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact if_neg (fun e => hj (hinj e))
  · simp

theorem lift_coeff_zero {L A B : Type} [Field L] [Fintype A] [DecidableEq B]
    (step : A → B) (a : A → L) (b : B)
    (h : ∀ j, step j ≠ b) :
    (∑ j, if step j = b then a j else 0) = 0 := by
  simp [h]

theorem mul_eval {L A B : Type} [Field L] [Fintype A] [Fintype B] [DecidableEq B]
    (step : A → B) (a : A → L) (v : A → L) (w : B → L) (X : L)
    (h : ∀ i, w (step i) = X * v i) :
    (∑ b, (∑ i, if step i = b then a i else 0) * w b) =
      X * ∑ i, a i * v i := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul, h]
  ring

def gamma {L A B G V : Type} [Field L] [Fintype A] [DecidableEq B]
    (step : V → A → B) (rows : G → A → L) : Matrix (V × G) B L :=
  Matrix.of fun p b => ∑ i, if step p.1 i = b then rows p.2 i else 0

theorem gamma_eval {L A B G V : Type} [Field L] [Fintype A] [Fintype B] [DecidableEq B]
    (step : V → A → B) (rows : G → A → L) (v : A → L) (w : B → L)
    (X : V → L) (h : ∀ j i, w (step j i) = X j * v i) (j : V) (g : G) :
    ∑ b, gamma step rows (j,g) b * w b = X j * ∑ i, rows g i * v i :=
  mul_eval (step j) (rows g) v w (X j) (h j)

#print axioms gamma_eval
end Q473Plus.Effect.Payload.HilbertSingle

