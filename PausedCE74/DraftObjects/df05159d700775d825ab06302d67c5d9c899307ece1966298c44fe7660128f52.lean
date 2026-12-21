import ThetaPower99
namespace Cartier473
theorem thetaAnti105 {L B X : Type*} [AddCommGroup L] [AddCommGroup B]
    (pull : X → L →+ L) (addPull fstPull sndPull : L →+ B)
    (antiPull : B →+ L) (invPull : L →+ L)
    (split : ∀ t : L, (∀ x : X, pull x t = t) →
      addPull t = fstPull t + sndPull t)
    (zeroPull : ∀ t, antiPull (addPull t) = 0)
    (first : ∀ t, antiPull (fstPull t) = t)
    (second : ∀ t, antiPull (sndPull t) = invPull t)
    (a b : L) (ha : invPull a = a) (hb : invPull b = b)
    (he : theta_translation94 pull a = theta_translation94 pull b) :
    (2 : ℕ) • (a - b) = 0 ∧ ∀ N : ℕ, (2 * N) • a = (2 * N) • b := by
  have h := zeroPull (a - b)
  rw [split _ (theta_invariant99 pull a b he), map_add, first, second,
    map_sub, ha, hb] at h
  have ht : (2 : ℕ) • (a - b) = 0 := by rw [two_smul, h]
  refine ⟨ht, ?_⟩
  intro N
  apply sub_eq_zero.mp
  rw [← smul_sub, Nat.mul_comm, mul_smul, ht, smul_zero]
end Cartier473
