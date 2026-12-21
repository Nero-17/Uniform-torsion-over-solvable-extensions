import Kummer473MarkedFiberBound102
namespace Q473.Kummer473
open AlgebraicGeometry CategoryTheory Finset
open scoped Classical

theorem repeatedFiberSupport102 {K : Type} [Field K] {C B : Scheme.{0}}
    [∀ x : C, Algebra K (C.residueField x)] (f : C ⟶ B) (y : B)
    (fiber : Set.Finite {x : C | f x = y}) (mark : Set C) (e : C → ℕ)
    {n : ℕ} (p : Fin n → C)
    (cover : ∀ x : C, f x = y → x ∈ mark → IsClosed ({x} : Set C) →
        FiniteDimensional K (C.residueField x) → ∃ i, p i = x) :
    (∑ x ∈ fiber.toFinset.filter (fun x => x ∈ mark ∧ IsClosed ({x} : Set C) ∧
        FiniteDimensional K (C.residueField x)), e x * Module.finrank K (C.residueField x))
      ≤ ∑ i, e (p i) * Module.finrank K (C.residueField (p i)) := by
  rw [markedDegreeSum83 p (fun x => e x * Module.finrank K (C.residueField x))]
  calc
    _ ≤ ∑ x ∈ univ.image p, e x * Module.finrank K (C.residueField x) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        obtain ⟨hx,hm,hc,hf⟩ := mem_filter.mp hx
        obtain ⟨i,hi⟩ := cover x (Set.Finite.mem_toFinset.mp hx) hm hc hf
        exact mem_image.mpr ⟨i,mem_univ _,hi⟩
      · exact fun _ _ _ => Nat.zero_le _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨i,hi,hix⟩ := mem_image.mp hx
      have h : 1 ≤ (univ.filter fun j => p j = x).card :=
        Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨hi,hix⟩⟩
      simpa only [one_mul] using Nat.mul_le_mul_right
        (e x * Module.finrank K (C.residueField x)) h

end Q473.Kummer473
