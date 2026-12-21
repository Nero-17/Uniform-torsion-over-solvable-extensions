import SamplesPolarRead265
namespace Q473Plus.Effect.Payload

theorem polarWordEquality274 {X Y : Type} (y : X → Y) (read : Y → Option X)
    (recover : ∀ x, read (y x) = some x) {l : ℕ} (v : Fin l → X) :
    (∀ i j, y (v i) = y (v j) ↔ v i = v j) ∧
    Nonempty (Set.range v ≃ Set.range (fun i => y (v i))) := by
  have hy := polarRead265 y read recover
  refine ⟨fun i j => hy.eq_iff, ?_⟩
  let e : Set.range v → Set.range (fun i => y (v i)) :=
    fun x => ⟨y x.val, by obtain ⟨i,hi⟩ := x.property; exact ⟨i,congrArg y hi⟩⟩
  refine ⟨Equiv.ofBijective e ⟨?_,?_⟩⟩
  · intro x z h
    exact Subtype.ext (hy (congrArg Subtype.val h))
  · rintro ⟨_,i,rfl⟩
    exact ⟨⟨v i,i,rfl⟩,rfl⟩

#print axioms polarWordEquality274
end Q473Plus.Effect.Payload
