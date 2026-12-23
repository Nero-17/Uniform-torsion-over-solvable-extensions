import Mathlib

open Filter

theorem s01_x91_height_density {α β : Type*} (B : ℕ → Finset α)
    (P : α → Prop) (R : α → List β → Prop)
    [DecidablePred P] [DecidablePred (fun x => ∀ l, R x l)]
    (hp : Tendsto (fun H => (((B H).filter P).card : ℝ) / (B H).card)
      atTop (nhds 1))
    (h : ∀ x, P x → ∀ l, R x l) :
    Tendsto (fun H => (((B H).filter (fun x => ∀ l, R x l)).card : ℝ) /
      (B H).card) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hp
    (show Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) from tendsto_const_nhds) ?_ ?_
  · intro H
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hb, hx'⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hb, h x hx'⟩
  · intro H
    by_cases hz : (B H).card = 0
    · simp [hz]
    · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hz :
          (0 : ℝ) < (B H).card)).mpr
      exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
