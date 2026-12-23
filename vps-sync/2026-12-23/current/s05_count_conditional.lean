import Mathlib

namespace Q473Plus.Count1285

open Finset

theorem firstChart {X : Type*} {n : ℕ} (S : Fin n → Type*)
    (point : ∀ i, S i → X) (cover : ∀ x, ∃ i, ∃ y, point i y = x) :
    ∃ f : X → Σ i, S i, Function.Injective f ∧
      ∀ x, point (f x).1 (f x).2 = x ∧
        ∀ i y, point i y = x → (f x).1 ≤ i := by
  classical
  let charts (x : X) := univ.filter (fun i => ∃ y, point i y = x)
  have ne (x : X) : (charts x).Nonempty := by
    obtain ⟨i, hi⟩ := cover x
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let first (x : X) := (charts x).min' (ne x)
  have hit (x : X) : ∃ y, point (first x) y = x :=
    (mem_filter.mp ((charts x).min'_mem (ne x))).2
  choose sol hsol using hit
  let f (x : X) : Σ i, S i := ⟨first x, sol x⟩
  have left : Function.LeftInverse (fun z : Σ i, S i => point z.1 z.2) f := hsol
  refine ⟨f, left.injective, fun x => ⟨hsol x, ?_⟩⟩
  intro i y hy
  exact min'_le (charts x) i (mem_filter.mpr ⟨mem_univ _, y, hy⟩)

theorem uniformBound {D : Type*} [Fintype D] (n : D → ℕ)
    (bound : ∀ d, Fin (n d) → ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ (d : D) (X : Type) [Fintype X]
      (S : Fin (n d) → Type) [∀ i, Fintype (S i)] (point : ∀ i, S i → X),
      (∀ x, ∃ i, ∃ y, point i y = x) →
      (∀ i, Fintype.card (S i) ≤ bound d i) → Fintype.card X ≤ B := by
  classical
  let total (d : D) := ∑ i, bound d i
  refine ⟨max 1 (univ.sup total), le_max_left _ _, ?_⟩
  intro d X _ S _ point cover h
  obtain ⟨f, hf, _⟩ := firstChart S point cover
  calc
    Fintype.card X ≤ Fintype.card (Σ i, S i) := Fintype.card_le_of_injective f hf
    _ = ∑ i, Fintype.card (S i) := Fintype.card_sigma
    _ ≤ total d := sum_le_sum (fun i _ => h i)
    _ ≤ univ.sup total := le_sup (f := total) (mem_univ d)
    _ ≤ max 1 (univ.sup total) := le_max_right _ _

end Q473Plus.Count1285
