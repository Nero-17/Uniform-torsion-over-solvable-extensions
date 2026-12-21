import Kummer473IndicatorCommonMarkPull2548

namespace Q473.Kummer473
open Finset
variable {α R : Type} [CommRing R] [DecidableEq α] {n : ℕ}

theorem markedIdealProduct83 (D : α → Ideal R) (p : Fin n → α) :
    ∏ i, D (p i) = ∏ a ∈ univ.image p,
      D a ^ (univ.filter (fun i => p i = a)).card := by
  calc
    _ = ∏ i, ∏ a ∈ univ.image p, if p i = a then D a else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      have hi : p i ∈ univ.image p := mem_image.mpr ⟨i,mem_univ i,rfl⟩
      rw [prod_eq_single_of_mem (p i) hi]
      · simp
      · intro a _ hne
        exact if_neg (Ne.symm hne)
    _ = _ := by
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro a _
      rw [← Finset.prod_filter, Finset.prod_const]

theorem markedDegreeSum83 (p : Fin n → α) (w : α → ℕ) :
    ∑ i, w (p i) = ∑ a ∈ univ.image p,
      (univ.filter fun i => p i = a).card * w a := by
  calc
    _ = ∑ i, ∑ a ∈ univ.image p, if p i = a then w a else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      have hi : p i ∈ univ.image p := mem_image.mpr ⟨i,mem_univ i,rfl⟩
      rw [sum_eq_single_of_mem (p i) hi]
      · simp
      · intro a _ hne
        exact if_neg (Ne.symm hne)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

theorem markedMultiplicitySum83 (p : Fin n → α) :
    (∑ a ∈ univ.image p, (univ.filter fun i => p i = a).card) = n := by
  simpa using (markedDegreeSum83 p (fun _ => 1)).symm

end Q473.Kummer473
