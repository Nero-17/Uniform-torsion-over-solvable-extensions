import SamplesPolarRead265
namespace Q473Plus.Effect.Payload

theorem polarRawLabels273 {X Y T J M : Type*} [Zero M]
    (p : X ↪ T) (y : X → Y) (f : Y → Option T)
    (hf : ∀ x, f (y x) = some (p x))
    (P : Y → Prop) (den : Y → J → M)
    (mem : ∀ x, P (y x))
    (nz : ∀ x j, den (y x) j ≠ 0) :
    ∃ read : Y → Option X,
      (∀ x, read (y x) = some x) ∧
      (∀ x, P (y x)) ∧
      (∀ x j, den (y x) j ≠ 0) := by
  have hy : Function.Injective y := by
    intro x x' h
    have he := congrArg f h
    rw [hf x, hf x'] at he
    exact p.injective (Option.some.inj he)
  obtain ⟨read, recover⟩ := polarRead265_exists y hy
  exact ⟨read, recover, mem, nz⟩

#print axioms polarRawLabels273
end Q473Plus.Effect.Payload
