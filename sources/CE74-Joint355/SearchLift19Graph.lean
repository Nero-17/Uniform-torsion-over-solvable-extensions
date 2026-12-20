import SearchRules

namespace Q473Plus.Effect.FiniteProof.Lift19

theorem lifts_card {Y : Type} (L : Y → Prop) (D : ℕ) :
    (¬ ∃ f : Fin (D+1) → Y, Function.Injective f ∧ ∀ i, L (f i)) ↔
      Finite {y // L y} ∧ Nat.card {y // L y} ≤ D := by
  classical
  constructor
  · intro h
    have hn : ¬ Nonempty (Fin (D+1) ↪ {y // L y}) := by
      rintro ⟨e⟩
      exact h ⟨fun i => (e i).val, fun _ _ he => e.injective (Subtype.ext he),
        fun i => (e i).property⟩
    have hf : Finite {y // L y} := by
      by_contra hfin
      letI : Infinite {y // L y} := ⟨hfin⟩
      exact hn ⟨(Fin.valEmbedding (n := D+1)).trans (Infinite.natEmbedding _)⟩
    letI := Fintype.ofFinite {y // L y}
    refine ⟨hf, ?_⟩
    rw [Nat.card_eq_fintype_card]
    by_contra! hlt
    exact hn ⟨(Fin.castLEEmb (Nat.succ_le_of_lt hlt)).trans
      (Fintype.equivFin _).symm.toEmbedding⟩
  · rintro ⟨hf, hb⟩ ⟨f, hi, hl⟩
    let e : Fin (D+1) → {y // L y} := fun i => ⟨f i, hl i⟩
    have he : Function.Injective e := fun _ _ h => hi (congrArg Subtype.val h)
    have hle := Nat.card_le_card_of_injective e he
    rw [Nat.card_fin] at hle
    exact Nat.not_succ_le_self D (hle.trans hb)

theorem rational_assignment {X Y Z I : Type} (L : Y → Prop)
    (G : X → Y → Prop) (child : Z → X → Prop)
    (j : Z → Y) (hj : Function.Injective j) (act : I → Y → Y)
    (fixed : ∀ y, (∀ i, act i y = y) → y ∈ Set.range j)
    (stable : ∀ x y i, G x y → G x (act i y))
    (total : ¬ ∃ x, ¬ ∃ y, G x y)
    (single : ¬ ∃ x y z, G x y ∧ G x z ∧ y ≠ z)
    (valid : ∀ x y, G x y → L y)
    (inside : ∀ x z, G x (j z) → child z x) :
    ∃ f : X → {z // L (j z)}, ∀ x, child (f x).val x ∧
      ∀ z, G x (j z) ↔ z = (f x).val := by
  classical
  have hex : ∀ x, ∃ z : {z // L (j z)}, G x (j z.val) := by
    intro x
    obtain ⟨y, hy⟩ : ∃ y, G x y := by
      by_contra h
      exact total ⟨x,h⟩
    have inv : ∀ i, act i y = y := by
      intro i
      by_contra h
      exact single ⟨x,_,_,stable x y i hy,hy,h⟩
    obtain ⟨z,rfl⟩ := fixed y inv
    exact ⟨⟨z,valid _ _ hy⟩,hy⟩
  choose f hf using hex
  refine ⟨f, fun x => ⟨inside _ _ (hf x), fun z => ⟨?_, ?_⟩⟩⟩
  · intro hz
    apply hj
    by_contra h
    exact single ⟨x,_,_,hz,hf x,h⟩
  · rintro rfl
    exact hf x

#print axioms lifts_card
#print axioms rational_assignment
end Q473Plus.Effect.FiniteProof.Lift19
