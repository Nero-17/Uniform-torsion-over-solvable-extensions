import Mathlib
namespace Q473.CE74.Twist2565
open Filter

theorem cofinal_multiple (q : ℕ) (hq : 0 < q) :
    Tendsto (fun n : ℕ => q * n) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop b] with n hn
  exact hn.trans (Nat.le_mul_of_pos_left n hq)

theorem twistQ_of_twist {D : Type*} [AddCommGroup D]
    (generated : D → Prop) (A : D) (q : ℕ) (hq : 0 < q)
    (twist : ∀ T : D, ∀ᶠ n : ℕ in atTop, generated (n • A + T)) :
    ∀ T : D, ∀ᶠ n : ℕ in atTop, generated (n • (q • A) + T) := by
  intro T
  filter_upwards [(cofinal_multiple q hq).eventually (twist T)] with n hn
  change generated ((q * n) • A + T) at hn
  rw [← mul_smul, Nat.mul_comm n q]
  exact hn
end Q473.CE74.Twist2565
#print axioms Q473.CE74.Twist2565.twistQ_of_twist