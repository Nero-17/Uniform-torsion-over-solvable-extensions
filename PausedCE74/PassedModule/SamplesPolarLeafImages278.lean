import Mathlib
namespace Q473Plus.Effect.Payload

theorem polarLeafImages278 {M T : Type} [Finite T] {a : ℕ}
    (P : (Fin a → M) → Prop) (g : T → Fin a → M)
    (realize : ∀ y, P y → ∃ t, g t = y) :
    Finite {y // P y} := by
  classical
  let encode : {y // P y} → T := fun y => (realize y.val y.property).choose
  have hencode (y : {y // P y}) : g (encode y) = y.val :=
    (realize y.val y.property).choose_spec
  apply Finite.of_injective encode
  intro y z h
  exact Subtype.ext ((hencode y).symm.trans ((congrArg g h).trans (hencode z)))

#print axioms polarLeafImages278
end Q473Plus.Effect.Payload
