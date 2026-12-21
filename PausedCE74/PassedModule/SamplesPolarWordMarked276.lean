import Mathlib
namespace Q473Plus.Effect.Payload

theorem polarWordMarked276 {X T Y Z : Type*} (p : X ↪ T)
    (y : X → Y) (z : X → Z) (f : Y → Option T) (g : Z → Option T)
    (left : ∀ x, f (y x) = some (p x)) (right : ∀ x, g (z x) = some (p x))
    {l : ℕ} (v w : Fin l → X) :
    (∀ k, f (y (v k)) = g (z (w k))) ↔ v = w := by
  constructor
  · intro h
    funext k
    exact p.injective (Option.some.inj ((left (v k)).symm.trans ((h k).trans (right (w k)))))
  · rintro rfl k
    exact (left (v k)).trans (right (v k)).symm

#print axioms polarWordMarked276
end Q473Plus.Effect.Payload
