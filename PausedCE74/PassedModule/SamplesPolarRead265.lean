import SamplesPolarInverse253
namespace Q473Plus.Effect.Payload
theorem polarRead265 {X Y : Type*} (y : X → Y) (read : Y → Option X)
    (recover : ∀ x, read (y x) = some x) : Function.Injective y := by
  intro x x' h
  exact Option.some.inj ((recover x).symm.trans ((congrArg read h).trans (recover x')))

theorem polarRead265_exists {X Y : Type*} (y : X → Y) (hy : Function.Injective y) :
    ∃ read : Y → Option X, ∀ x, read (y x) = some x := by
  classical
  refine ⟨fun t => if h : ∃ x, y x = t then some h.choose else none, ?_⟩
  intro x
  have hx : ∃ a, y a = y x := ⟨x, rfl⟩
  simp only [dif_pos hx]
  exact congrArg some (hy hx.choose_spec)
#print axioms polarRead265
#print axioms polarRead265_exists
end Q473Plus.Effect.Payload
