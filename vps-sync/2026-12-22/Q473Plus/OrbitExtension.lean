import Mathlib
namespace Q473Plus

theorem orbit_extension {I J B Z X : Type} [Nonempty I] (a : I → B) (b : J → B)
    (f : I → Z → X) (g : J → Z → X) (ha : Function.Injective a)
    (hb : ∀ j k, b j = b k → g j = g k)
    (hab : ∀ i j, a i = b j → f i = g j) :
    ∃ F : B → Z → X, (∀ i, F (a i) = f i) ∧ ∀ j, F (b j) = g j := by
  classical
  let d : B → Z → X := fun _ => f (Classical.arbitrary I)
  refine ⟨Function.extend a f (Function.extend b g d),fun i => ha.extend_apply _ _ i,?_⟩
  intro j
  by_cases h : ∃ i, a i = b j
  · obtain ⟨i,hi⟩ := h
    rw [← hi,ha.extend_apply]
    exact hab i j hi
  · unfold Function.extend
    rw [dif_neg h,dif_pos (show ∃ k, b k = b j from ⟨j,rfl⟩)]
    exact hb _ j (Classical.choose_spec (show ∃ k, b k = b j from ⟨j,rfl⟩))

end Q473Plus

