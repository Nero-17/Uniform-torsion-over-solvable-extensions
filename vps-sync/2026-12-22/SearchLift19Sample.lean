import SearchLift19Graph
import SearchCode

namespace Q473Plus.Effect.FiniteProof.Lift19

theorem graph_sample {α Y I : Type} (occ : α → ℕ → Prop) (b : α)
    (s : Finset ℕ) (D : ℕ) (L : Y → Prop)
    (G : ℕ → Y → Prop) (child : ℕ → ℕ → Prop)
    (j : ℕ → Y) (hj : Function.Injective j) (act : I → Y → Y)
    (fixed : ∀ y, (∀ i, act i y = y) → y ∈ Set.range j)
    (stable : ∀ x ∈ s, ∀ y i, G x y → G x (act i y))
    (degree : ¬ ∃ f : Fin (D+1) → Y, Function.Injective f ∧ ∀ i, L (f i))
    (total : ¬ ∃ x ∈ s, ¬ ∃ y, G x y)
    (single : ¬ ∃ x ∈ s, ∃ y z, G x y ∧ G x z ∧ y ≠ z)
    (valid : ∀ x ∈ s, ∀ y, G x y → L y)
    (inside : ∀ x ∈ s, ∀ z, G x (j z) → child z x)
    (realize : ∀ z, L (j z) → ∀ t : Finset ℕ, t ⊆ s →
      (∀ x ∈ t, child z x) → occ b t.card) :
    sampleCheck occ s.card (.branches D b) := by
  classical
  obtain ⟨hf,hb⟩ := (lifts_card L D).mp degree
  obtain ⟨f,hf'⟩ := rational_assignment L (fun x : ↥s => G x.val)
    (fun z x => child z x.val) j hj act fixed
    (fun x => stable _ x.property)
    (by rintro ⟨x,h⟩; exact total ⟨_,x.property,h⟩)
    (by rintro ⟨x,h⟩; exact single ⟨_,x.property,h⟩)
    (fun x => valid _ x.property) (fun x => inside _ x.property)
  let F : ℕ → ℕ := fun x => if h : x ∈ s then (f ⟨x,h⟩).val else 0
  have eq (x : ℕ) (h : x ∈ s) : F x = (f ⟨x,h⟩).val := dif_pos h
  have hl (z : ℕ) (hz : z ∈ s.image F) : L (j z) := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    rw [eq x hx]
    exact (f ⟨x,hx⟩).property
  refine ⟨s,F,rfl,?_,?_⟩
  · let e : ↥(s.image F) → {y // L y} := fun z => ⟨j z.val,hl _ z.property⟩
    have he : Function.Injective e := fun _ _ h => Subtype.ext (hj (congrArg Subtype.val h))
    have h := (Nat.card_le_card_of_injective e he).trans hb
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using h
  · intro z hz
    refine realize z (hl _ hz) _ (Finset.filter_subset _ _) ?_
    intro x hx
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
    rw [← he, eq x hx]
    exact (hf' ⟨x,hx⟩).1

#print axioms graph_sample
end Q473Plus.Effect.FiniteProof.Lift19
