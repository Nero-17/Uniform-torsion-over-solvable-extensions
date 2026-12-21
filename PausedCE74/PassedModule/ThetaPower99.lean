import PolarKernel94
import ThetaDifference94

namespace Cartier473

theorem theta_invariant99 {L X : Type*} [AddCommGroup L]
    (pull : X → L →+ L) (a b : L)
    (he : theta_translation94 pull a = theta_translation94 pull b)
    (x : X) : pull x (a - b) = a - b := by
  have hz : theta_translation94 pull (a - b) = 0 := by
    rw [map_sub, he, sub_self]
  exact sub_eq_zero.mp (show pull x (a - b) - (a - b) = 0 from congrFun hz x)

theorem theta_power99 {L X : Type*} [AddCommGroup L]
    (P : AddSubgroup L) (pull : X → L →+ L)
    (invariant : ∀ t : L, (∀ x : X, pull x t = t) → t ∈ P)
    (inversion : L →+ L) (inverse : ∀ t ∈ P, inversion t = -t)
    (a b : L) (ha : inversion a = a) (hb : inversion b = b)
    (he : theta_translation94 pull a = theta_translation94 pull b) :
    ∀ N : ℕ, (2 * N) • a = (2 * N) • b := by
  exact (thetaDifference94 P inversion inverse a b ha hb
    (invariant (a - b) (theta_invariant99 pull a b he))).2.2

end Cartier473
