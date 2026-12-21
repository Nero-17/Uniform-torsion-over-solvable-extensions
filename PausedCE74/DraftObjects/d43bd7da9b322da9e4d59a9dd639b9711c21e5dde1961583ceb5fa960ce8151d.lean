import ThetaAnti105
namespace Cartier473
theorem thetaSplit105 {L B X : Type*} [AddCommGroup L] [AddCommGroup B]
    (pull : X → L →+ L) (addPull fstPull sndPull : L →+ B)
    (slice : X → B →+ L) (axis : B →+ L)
    (fiber : ∀ x t, slice x (addPull t) = pull x t)
    (left : ∀ x t, slice x (fstPull t) = t)
    (right : ∀ x t, slice x (sndPull t) = 0)
    (axisAdd : ∀ t, axis (addPull t) = t)
    (axisLeft : ∀ t, axis (fstPull t) = 0)
    (axisRight : ∀ t, axis (sndPull t) = t)
    (seesaw : ∀ b : B, (∀ x, slice x b = 0) → axis b = 0 → b = 0)
    (t : L) (ht : ∀ x, pull x t = t) :
    addPull t = fstPull t + sndPull t := by
  apply sub_eq_zero.mp
  apply seesaw
  · intro x
    rw [map_sub, map_add, fiber, left, right, ht, add_zero, sub_self]
  · rw [map_sub, map_add, axisAdd, axisLeft, axisRight, zero_add, sub_self]
end Cartier473
