import Mathlib
namespace Q473Plus.Effect.Payload

theorem polarWordPerm283 {X Y : Type} {l : ℕ}
    (y : X → Y) (read : Y → Option X) (restore : ∀ x, read (y x) = some x)
    (v : Fin l → X) (σ : Equiv.Perm (Fin l)) :
    (fun i => y (v (σ i))) = (fun i => y (v i)) ↔ (fun i => v (σ i)) = v := by
  constructor
  · intro h
    funext i
    exact Option.some.inj ((restore (v (σ i))).symm.trans
      ((congrArg read (congrFun h i)).trans (restore (v i))))
  · intro h
    funext i
    exact congrArg y (congrFun h i)

#print axioms polarWordPerm283
end Q473Plus.Effect.Payload
