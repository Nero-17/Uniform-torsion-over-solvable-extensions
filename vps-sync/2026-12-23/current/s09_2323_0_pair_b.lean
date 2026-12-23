import Mathlib

namespace Q473.CE74.BlockEntry2323

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]

private theorem sum_small {ι : Type*} [Fintype ι] (q : R) (x : ι → R)
    (h : ∀ i, ∃ y ∈ IsLocalRing.maximalIdeal R, x i = q * y) :
    ∃ y ∈ IsLocalRing.maximalIdeal R, ∑ i, x i = q * y := by
  choose y hy he using h
  refine ⟨∑ i, y i, Ideal.sum_mem _ (fun i _ => hy i), ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => he i)

theorem block_entry {ι κ : Type*} [Fintype ι] [Fintype κ]
    (β : ι → R) (f : ι → ι → Matrix κ κ R) (w : κ → R)
    (ℓ : R) (hℓ : ℓ ≠ 0) (hnon : ¬ IsUnit ℓ)
    (b n : ℕ) (hbn : b < n) (primitive : ∃ k, IsUnit (w k))
    (lower : ∀ c : R, ∃ z : ι → κ → R, ∀ k,
      ℓ ^ n ∣ ℓ ^ b * (c * w k) -
        ∑ j, ∑ t, (∑ i, β i * f i j k t) * z j t) :
    ∃ j k t, ¬ ∃ y ∈ IsLocalRing.maximalIdeal R,
      (∑ i, β i * f i j k t) = ℓ ^ b * y := by
  classical
  obtain ⟨k, hk⟩ := primitive
  obtain ⟨z, hz⟩ := lower 1
  obtain ⟨r, hr⟩ := hz k
  rw [one_mul, sub_eq_iff_eq_add] at hr
  by_contra! hall
  have hs : ∃ y ∈ IsLocalRing.maximalIdeal R,
      (∑ j, ∑ t, (∑ i, β i * f i j k t) * z j t) = ℓ ^ b * y := by
    apply sum_small
    intro j
    apply sum_small
    intro t
    obtain ⟨y, hy, he⟩ := hall j k t
    refine ⟨z j t * y, (IsLocalRing.maximalIdeal R).mul_mem_left _ hy, ?_⟩
    rw [he]
    ring
  obtain ⟨y, hy, hey⟩ := hs
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hbn
  have hl : ℓ ∈ IsLocalRing.maximalIdeal R := hnon
  have he : w k = ℓ * (ℓ ^ m * r) + y := by
    apply mul_left_cancel₀ (pow_ne_zero b hℓ)
    rw [hr, hey, hm, pow_add, pow_succ ℓ b]
    ring
  have hw : w k ∈ IsLocalRing.maximalIdeal R := by
    rw [he]
    exact (IsLocalRing.maximalIdeal R).add_mem
      ((IsLocalRing.maximalIdeal R).mul_mem_right _ hl) hy
  exact (show ¬ IsUnit (w k) from hw) hk

end Q473.CE74.BlockEntry2323
