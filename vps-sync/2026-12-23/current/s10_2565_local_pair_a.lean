import Mathlib

namespace Q473.CE74.Twist2565
open Filter

/-- Apply eventual generation to the ample class, its positive multiple,
and the indicated fixed twists. The same exponent works for every twist. -/
theorem simultaneous_twist {D I : Type*} [AddCommGroup D] [Finite I]
    (generated : D → Prop) (A qL : D) (E : I → D) (q : ℕ)
    (twist : ∀ T : D, ∀ᶠ n : ℕ in atTop, generated (n • A + T))
    (twistQ : ∀ T : D, ∀ᶠ n : ℕ in atTop, generated (n • (q • A) + T)) :
    ∃ H : D, generated (q • H - qL) ∧ generated H ∧
      ∀ i : I, generated (H + E i) := by
  have allE : ∀ᶠ n : ℕ in atTop, ∀ i : I, generated (n • A + E i) :=
    eventually_all.mpr fun i => twist (E i)
  obtain ⟨n, hn, hz, he⟩ := ((twistQ (-qL)).and ((twist 0).and allE)).exists
  refine ⟨n • A, ?_, by simpa using hz, he⟩
  rw [sub_eq_add_neg, smul_comm q n A]
  exact hn

end Q473.CE74.Twist2565
