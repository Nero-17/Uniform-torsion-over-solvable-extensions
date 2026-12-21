import SearchChart
namespace Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query
variable {R k α : Type} [Field k] {p r : ℕ} (c : R → k)
    (chart : α → Query R (Fin r ⊕ Fin p))


theorem chartOccurs_fixedFiber65 (Ω : Type) [Field Ω] [Algebra k Ω] (a : α) (m : ℕ) :
    chartOccurs c chart Ω a m ↔
      ∃ x : Fin p → Ω, Nonempty (Fin m ↪ {y : Fin r → Ω // holds c (chart a) (Sum.elim y x)}) := by
  constructor
  · rintro ⟨x, v, sep, sat⟩
    exact ⟨x, ⟨⟨fun i => ⟨v i, sat i⟩, fun _ _ e => sep (congrArg Subtype.val e)⟩⟩⟩
  · rintro ⟨x, ⟨q⟩⟩
    exact ⟨x, fun i => (q i).val, fun _ _ e => q.injective (Subtype.ext e), fun i => (q i).property⟩

theorem chartOccurs_sameBase65 {Ω : Type} [Field Ω] [Algebra k Ω] (a : α)
    {Y : Type*} (x : Fin p → Ω) (v : Y → Fin r → Ω)
    (sat : ∀ y, holds c (chart a) (Sum.elim (v y) x))
    (sep : Function.Injective v) {m : ℕ} (q : Fin m ↪ Y) :
    chartOccurs c chart Ω a m :=
  ⟨x, fun i => v (q i), sep.comp q.injective, fun i => sat (q i)⟩

theorem chartOccurs_project65 {Ω : Type} [Field Ω] [Algebra k Ω] (a : α)
    {Y : Type*} (x : Fin p → Ω)
    (project : {y : Fin r → Ω // holds c (chart a) (Sum.elim y x)} → Y)
    (v : Y → Fin r → Ω)
    (back : ∀ y, v (project y) = y.val) {m : ℕ}
    (q : Fin m ↪ {y : Fin r → Ω // holds c (chart a) (Sum.elim y x)}) :
    Nonempty (Fin m ↪ Y) := by
  refine ⟨⟨fun i => project (q i), ?_⟩⟩
  intro i j e
  exact q.injective (Subtype.ext ((back (q i)).symm.trans ((congrArg v e).trans (back (q j)))))

#print axioms chartOccurs_fixedFiber65
#print axioms chartOccurs_sameBase65
#print axioms chartOccurs_project65
end Q473Plus.Effect.FiniteProof
