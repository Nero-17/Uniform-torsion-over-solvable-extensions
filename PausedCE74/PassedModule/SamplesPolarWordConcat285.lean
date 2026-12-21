import Mathlib

namespace Q473Plus.Effect.Payload

-- polarReadTree270: both ordered blocks use the same raw i b hb decoder.
theorem polarWordConcat285 {X Y : Type*} (y : X → Y) (read : Y → Option X)
    (recover : ∀ x, read (y x) = some x) {n m : ℕ}
    (v : Fin n → X) (w : Fin m → X) :
    (∀ i, read (Fin.append (y ∘ v) (y ∘ w) i) = some (Fin.append v w i)) ∧
    (∀ (v' : Fin n → X) (w' : Fin m → X),
      Fin.append (y ∘ v) (y ∘ w) = Fin.append (y ∘ v') (y ∘ w') ↔
        v = v' ∧ w = w') := by
  have inj : Function.Injective y := by
    intro x z h
    have he := congrArg read h
    rw [recover, recover] at he
    exact Option.some.inj he
  constructor
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [recover]
    · intro j
      simp [recover]
  · intro v' w'
    constructor
    · intro h
      constructor
      · funext j
        apply inj
        simpa using congrFun h (Fin.castAdd m j)
      · funext j
        apply inj
        simpa using congrFun h (Fin.natAdd n j)
    · rintro ⟨rfl, rfl⟩
      rfl

#print axioms polarWordConcat285
end Q473Plus.Effect.Payload
