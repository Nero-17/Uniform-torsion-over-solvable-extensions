import SearchRules
import Q473Plus.Effect.CoverPadded

namespace Q473Plus.Effect.FiniteProof

theorem cover_image {α : Type*} (occ : α → ℕ → Prop) (b : α) (d : ℕ)
    (s : Finset ℕ) {β : Type} [DecidableEq β] (f : ℕ → β)
    (hd : (s.image f).card ≤ d)
    (pieces : ∀ y ∈ s.image f, occ b (s.filter (fun x => f x = y)).card) :
    Represents (fun c m => m = 0 ∨ occ c m) (.cover d (.recurse b)) s.card := by
  classical
  have bound : Fintype.card ↥(s.image f) ≤ d := by simpa using hd
  refine Represents.cover_injected
    ((Fintype.equivFin ↥(s.image f)).toEmbedding.trans (Fin.castLEEmb bound))
    (fun y => (s.filter (fun x => f x = y.val)).card) ?_ ?_ (fun _ => Or.inl rfl)
  · intro y
    exact .recurse (Or.inr (pieces y.val y.property))
  · change s.card ≤ ∑ y ∈ (s.image f).attach, (s.filter (fun x => f x = y.val)).card
    rw [Finset.sum_attach (s.image f) (fun y => (s.filter (fun x => f x = y)).card)]
    exact (Finset.card_eq_sum_card_fiberwise (s := s) (t := s.image f) (f := f)
      (fun _ hx => Finset.mem_image_of_mem f hx)).le

end Q473Plus.Effect.FiniteProof
