import Mathlib

namespace Q473Plus.Moonen1205

theorem recover {G : Type*} [Monoid G] {N : ℕ} (odd : Odd N)
    (z : G) (hz : z ^ N = 1) : (z ^ 2) ^ ((N + 1) / 2) = z := by
  have h : 2 * ((N + 1) / 2) = N + 1 := by
    obtain ⟨k, hk⟩ := odd
    omega
  rw [← pow_mul, h, pow_succ, hz, one_mul]

/-- The ordered commutator is evaluated on bundle lifts in the order of
Moonen 11.20 (3). The geometric identification is an explicit input. -/
theorem pairing_test {I P B G : Type*} [Add P] [Monoid G]
    {N : ℕ} (odd : Odd N) (pol : P) (lift : I → B)
    (orderedComm : B → B → G) (pairing : P → I → I → G)
    (prescribed : I → I → G)
    (moonen : ∀ i j, orderedComm (lift i) (lift j) = pairing (pol + pol) i j)
    (additive : ∀ a b i j, pairing (a + b) i j = pairing a i j * pairing b i j)
    (torsion : ∀ i j, pairing pol i j ^ N = 1)
    (fixed : ∀ i j, prescribed i j ^ N = 1) :
    (∀ i j, orderedComm (lift i) (lift j) = pairing pol i j ^ 2) ∧
    (∀ i j, orderedComm (lift i) (lift j) ^ ((N + 1) / 2) = pairing pol i j) ∧
    ((∀ i j, orderedComm (lift i) (lift j) = prescribed i j ^ 2) ↔
      pairing pol = prescribed) := by
  have sq (i j : I) : orderedComm (lift i) (lift j) = pairing pol i j ^ 2 := by
    rw [moonen, additive, pow_two]
  have back (i j : I) :
      orderedComm (lift i) (lift j) ^ ((N + 1) / 2) = pairing pol i j := by
    rw [sq, recover odd _ (torsion i j)]
  refine ⟨sq, back, ?_⟩
  constructor
  · intro test
    funext i j
    calc
      pairing pol i j = orderedComm (lift i) (lift j) ^ ((N + 1) / 2) :=
        (back i j).symm
      _ = (prescribed i j ^ 2) ^ ((N + 1) / 2) := by rw [test]
      _ = prescribed i j := recover odd _ (fixed i j)
  · intro h i j
    rw [sq, h]

end Q473Plus.Moonen1205
