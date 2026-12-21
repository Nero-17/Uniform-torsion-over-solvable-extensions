import Mathlib

namespace Cartier473

theorem theta_diff_pic94 {L M : Type*} [AddCommGroup L] [AddCommGroup M]
    (P : AddSubgroup L) (φ : L →+ M) (hker : φ.ker ≤ P)
    (a b : L) (he : φ a = φ b) : a - b ∈ P := by
  apply hker
  change φ (a - b) = 0
  rw [map_sub, he, sub_self]

def theta_translation94 {L X : Type*} [AddCommGroup L]
    (pull : X → L →+ L) : L →+ (X → L) where
  toFun a x := pull x a - a
  map_zero' := by
    funext x
    change pull x 0 - 0 = 0
    rw [map_zero, sub_zero]
  map_add' a b := by
    funext x
    change pull x (a + b) - (a + b) = (pull x a - a) + (pull x b - b)
    rw [map_add]
    abel

theorem theta_translation_diff94 {L X : Type*} [AddCommGroup L]
    (P : AddSubgroup L) (pull : X → L →+ L)
    (invariant : ∀ t : L, (∀ x : X, pull x t = t) → t ∈ P)
    (a b : L) (same : ∀ x : X, pull x a - a = pull x b - b) :
    a - b ∈ P := by
  refine theta_diff_pic94 P (theta_translation94 pull) ?_ a b (funext same)
  intro t ht
  apply invariant t
  intro x
  change theta_translation94 pull t = 0 at ht
  exact sub_eq_zero.mp (show pull x t - t = 0 from congrFun ht x)

end Cartier473
