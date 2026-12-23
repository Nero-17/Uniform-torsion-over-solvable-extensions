import Mathlib

namespace Q473.CE74.Geom2999
open Finset IsLocalRing

private theorem stable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (J : Ideal R) (z y : A) (hy : y ∈ J • (⊤ : Submodule R A)) :
    z * y ∈ J • (⊤ : Submodule R A) ∧ y * z ∈ J • (⊤ : Submodule R A) := by
  refine Submodule.smul_induction_on hy ?_ ?_
  · intro r hr a _
    rw [mul_smul_comm, smul_mul_assoc]
    exact ⟨Submodule.smul_mem_smul hr Submodule.mem_top,
      Submodule.smul_mem_smul hr Submodule.mem_top⟩
  · intro a b ha hb
    rw [mul_add, add_mul]
    exact ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩

theorem geometric_inverse {p : ℕ} [Fact p.Prime] {A : Type*} [Ring A]
    [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A]
    [IsAdicComplete (maximalIdeal ℤ_[p]) A]
    (r : ℤ_[p]) (hr : r ∈ maximalIdeal ℤ_[p]) (a : A) :
    ∃ b : A, (1 - r • a) * b = 1 ∧ b * (1 - r • a) = 1 ∧
      ∀ n : ℕ, b - (∑ i ∈ range n, (r • a) ^ i) ∈
        (maximalIdeal ℤ_[p]) ^ n • (⊤ : Submodule ℤ_[p] A) := by
  let I := maximalIdeal ℤ_[p]
  let x := r • a
  let F : ℕ → Submodule ℤ_[p] A := fun n => I ^ n • (⊤ : Submodule ℤ_[p] A)
  let s : ℕ → A := fun n => ∑ i ∈ range n, x ^ i
  have power (n : ℕ) : x ^ n ∈ F n := by
    unfold x
    rw [smul_pow]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hr n) Submodule.mem_top
  have compat : ∀ {m n : ℕ}, m ≤ n → s m ≡ s n [SMOD F m] := by
    intro m n h
    rw [SModEq.sub_mem]
    unfold s
    rw [← add_tsub_cancel_of_le h, sum_range_add, ← sub_sub, sub_self, zero_sub]
    apply (F m).neg_mem
    apply Submodule.sum_mem
    intro k _
    rw [pow_add]
    exact (stable (I ^ m) (x ^ k) (x ^ m) (power m)).2
  obtain ⟨b, hb⟩ := IsPrecomplete.prec' (I := I) s @compat
  have tail (n : ℕ) : b - s n ∈ F n := SModEq.sub_mem.mp (hb n).symm
  refine ⟨b, ?_, ?_, tail⟩
  · apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro n
    rw [SModEq.sub_mem]
    change (1 - x) * b - 1 ∈ F n
    have hm := (stable (I ^ n) (1 - x) (b - s n) (tail n)).1
    have hs : (1 - x) * s n = 1 - x ^ n := mul_neg_geom_sum x n
    rw [mul_sub, hs] at hm
    convert (F n).sub_mem hm (power n) using 1
    abel
  · apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro n
    rw [SModEq.sub_mem]
    change b * (1 - x) - 1 ∈ F n
    have hm := (stable (I ^ n) (1 - x) (b - s n) (tail n)).2
    have hs : s n * (1 - x) = 1 - x ^ n := geom_sum_mul_neg x n
    rw [sub_mul, hs] at hm
    convert (F n).sub_mem hm (power n) using 1
    abel

#print axioms geometric_inverse
end Q473.CE74.Geom2999
