import Q473SamplesFiniteImageReindex

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry

theorem distinctOrderedOutputs {α β : Type*} (f : α → β)
    [Finite ↥(Set.range f)] (n : ℕ) :
    Nat.card ↥(Set.range (fun u : Fin n → α => fun j => f (u j))) =
      Nat.card ↥(Set.range f) ^ n := by
  classical
  let push : (Fin n → ↥(Set.range f)) → Fin n → β := fun u j => (u j).val
  have inj : Function.Injective push := by
    intro u v eq
    exact funext fun j => Subtype.ext (congrFun eq j)
  have image : Set.range (fun u : Fin n → α => fun j => f (u j)) = Set.range push := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨fun j => ⟨f (u j), u j, rfl⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      choose w hw using fun j => (u j).property
      exact ⟨w, funext hw⟩
  letI : Fintype ↥(Set.range f) := Fintype.ofFinite _
  rw [image, ← Nat.card_congr (Equiv.ofInjective push inj)]
  simp [Nat.card_eq_fintype_card, Fintype.card_fun]

theorem distinctOrderedPointOutputs {α β : Type*} {k : ℕ}
    (points : Fin k ↪ β) (f : α → Fin k) (n : ℕ) :
    Nat.card ↥(Set.range (fun u : Fin n → α => fun j => points (f (u j)))) =
      Nat.card ↥(Set.range f) ^ n := by
  classical
  let push : (Fin n → Fin k) → Fin n → β := fun v j => points (v j)
  let out : (Fin n → α) → Fin n → Fin k := fun u j => f (u j)
  let lift : ↥(Set.range out) → Fin n → β := fun v => push v.val
  have inj : Function.Injective lift := by
    intro u v eq
    exact Subtype.ext (funext fun j => points.injective (congrFun eq j))
  have image : Set.range (fun u : Fin n → α => fun j => points (f (u j))) =
      Set.range lift := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨⟨out u, u, rfl⟩, rfl⟩
    · rintro ⟨⟨v, u, rfl⟩, rfl⟩
      exact ⟨u, rfl⟩
  rw [image, ← Nat.card_congr (Equiv.ofInjective lift inj)]
  exact distinctOrderedOutputs f n

theorem distinctOrderedPointOutputs_zero {α β : Type*} {k : ℕ}
    (points : Fin k ↪ β) (f : α → Fin k) :
    Nat.card ↥(Set.range (fun u : Fin 0 → α => fun j => points (f (u j)))) = 1 := by
  rw [distinctOrderedPointOutputs points f 0, pow_zero]

#print axioms distinctOrderedPointOutputs_zero
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
