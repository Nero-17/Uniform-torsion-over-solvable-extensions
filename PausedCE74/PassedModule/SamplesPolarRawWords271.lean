import SamplesPolarRead265
namespace Q473Plus.Effect.Payload

theorem polarRawWords271 {X Y Z I J M : Type*} [Zero M]
    (z : Z) (y : X → Y) (read : Y → Option X)
    (recover : ∀ x, read (y x) = some x)
    (P : I → Z → Y → Prop) (den : Z → Y → J → M)
    (mem : ∀ x, ∃ i, P i z (y x)) (nz : ∀ x j, den z (y x) j ≠ 0) (l : ℕ) :
    Function.Injective (fun v : Fin l → X => fun k => y (v k)) ∧
    ∀ v : Fin l → X,
      (fun k => read (y (v k))) = (fun k => some (v k)) ∧
      (∀ k, ∃ i, P i z (y (v k))) ∧ ∀ k j, den z (y (v k)) j ≠ 0 := by
  constructor
  · intro v w h
    funext k
    exact polarRead265 y read recover (congrFun h k)
  · intro v
    exact ⟨funext (fun k => recover (v k)), fun k => mem (v k), fun k => nz (v k)⟩

#print axioms polarRawWords271
end Q473Plus.Effect.Payload
