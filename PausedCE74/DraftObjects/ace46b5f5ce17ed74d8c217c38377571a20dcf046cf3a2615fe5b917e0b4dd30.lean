import PolarKernel94
import ThetaDifference94

namespace Cartier473

theorem theta_invariant99 {L X : Type*} [AddCommGroup L]
    (pull : X → L →+ L) (a b : L)
    (he : theta_translation94 pull a = theta_translation94 pull b)
    (x : X) : pull x (a - b) = a - b := by
  have hx : pull x a - a = pull x b - b := congrFun he x
  rw [map_sub]
  exact sub_eq_sub_comm.mp hx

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
