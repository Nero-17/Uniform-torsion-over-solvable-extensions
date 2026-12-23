import Mathlib

namespace Q473.Cover1080

theorem uniform_cover_bound {ι T : Type*} [Fintype ι] (D : ℤ)
    (degree : T → ℕ) (X : T → Type*) (U : ∀ t, ι → Set (X t))
    (b : ℕ → ι → ℕ)
    (cover : ∀ t, ∀ x : X t, ∃ i, x ∈ U t i)
    (localBound : ∀ t, 1 ≤ degree t → (degree t : ℤ) ≤ D →
      ∀ i, (U t i).Finite ∧ Nat.card (U t i) ≤ b (degree t) i) :
    ∀ t, 1 ≤ degree t → (degree t : ℤ) ≤ D →
      (∃ f : X t → Σ i, ↥(U t i), Function.Injective f ∧ ∀ x, (f x).2.val = x) ∧
      Finite (X t) ∧ Nat.card (X t) ≤
        (Finset.Icc 1 D.toNat).sup (fun e => ∑ i, b e i) := by
  classical
  intro t hp hd
  choose j hj using cover t
  let f : X t → Σ i, ↥(U t i) := fun x => ⟨j x, x, hj x⟩
  have hf : Function.Injective f := by
    intro x y h
    exact congrArg (fun z : Σ i, ↥(U t i) => z.2.val) h
  letI : ∀ i, Finite ↥(U t i) := fun i => (localBound t hp hd i).1.to_subtype
  refine ⟨⟨f, hf, fun _ => rfl⟩, Finite.of_injective f hf, ?_⟩
  calc
    Nat.card (X t) ≤ Nat.card (Σ i, ↥(U t i)) := Nat.card_le_card_of_injective f hf
    _ = ∑ i, Nat.card (U t i) := Nat.card_sigma
    _ ≤ ∑ i, b (degree t) i := Finset.sum_le_sum fun i _ => (localBound t hp hd i).2
    _ ≤ (Finset.Icc 1 D.toNat).sup (fun e => ∑ i, b e i) :=
      Finset.le_sup (f := fun e => ∑ i, b e i) (Finset.mem_Icc.mpr ⟨hp, by omega⟩)

end Q473.Cover1080
