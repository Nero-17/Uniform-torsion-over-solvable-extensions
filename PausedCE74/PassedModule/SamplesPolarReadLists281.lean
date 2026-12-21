import Mathlib

namespace Q473Plus.Effect.Payload

-- polarReadTree270: use y, read, recover from raw i b hb.
theorem polarReadLists281 {X Y : Type*} (y : X → Y) (read : Y → Option X)
    (recover : ∀ x, read (y x) = some x) :
    (∀ xs : List X, (xs.map y).map read = xs.map some) ∧
      Function.Injective (List.map y) := by
  constructor
  · intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, List.map_cons, List.map_cons, recover, ih]
  · intro xs
    induction xs with
    | nil =>
      intro ys h
      cases ys with
      | nil => rfl
      | cons z zs => simp at h
    | cons x xs ih =>
      intro ys h
      cases ys with
      | nil => simp at h
      | cons z zs =>
        rw [List.map_cons, List.map_cons] at h
        obtain ⟨hx, ht⟩ := List.cons.inj h
        have he := congrArg read hx
        rw [recover, recover] at he
        exact congrArg₂ List.cons (Option.some.inj he) (ih ht)

#print axioms polarReadLists281
end Q473Plus.Effect.Payload
