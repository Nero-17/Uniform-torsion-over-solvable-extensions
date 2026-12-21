import Mathlib
namespace Q473Plus.Effect.Payload

theorem polarWordOption287 {X Y : Type} {n : ℕ}
    (read : Y → Option X) (y : X → Y)
    (restore : ∀ x, read (y x) = some x)
    (sound : ∀ t x, read t = some x → y x = t)
    (w : Fin n → Y) :
    (∀ i, ∃ x, read (w i) = some x) ↔
      ∃! v : Fin n → X, (fun i => y (v i)) = w := by
  constructor
  · intro h
    choose v hv using h
    refine ⟨v, ?_, ?_⟩
    · funext i
      exact sound (w i) (v i) (hv i)
    · intro u hu
      funext i
      have hi : y (u i) = w i := congrFun hu i
      exact Option.some.inj ((restore (u i)).symm.trans ((congrArg read hi).trans (hv i)))
  · rintro ⟨v, hv, _⟩
    intro i
    refine ⟨v i, ?_⟩
    have hi : y (v i) = w i := congrFun hv i
    rw [← hi]
    exact restore (v i)

#print axioms polarWordOption287
end Q473Plus.Effect.Payload
