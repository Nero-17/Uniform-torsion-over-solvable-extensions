import Mathlib

namespace Q473.LocalTwist

open Finset

/-- Fractional chart modules in a common function field. The transition
factor from chart j to chart k is (x j / x k)^b. -/
theorem twist_generators {ι G F : Type*} [Fintype ι] [Fintype G] [Field F]
    (x : ι → F) (hx : ∀ i, x i ≠ 0)
    (R : ι → Subring F) (M : ∀ j, Submodule (R j) F)
    (ratio : ∀ i j, x i / x j ∈ R j)
    (s : ι → G → F)
    (gen : ∀ i, Submodule.span (R i) (Set.range (s i)) = M i)
    (loc : ∀ p : ι × G × ι, ∃ n : ℕ, ∃ v ∈ M p.2.2,
      s p.1 p.2.1 = v / (x p.1 / x p.2.2)^n) :
    ∃ b : ℕ, 0 < b ∧ ∃ t : ι → G → ι → F,
      (∀ i g j, t i g j = (x i / x j)^b * s i g) ∧
      (∀ i g j, t i g j ∈ M j) ∧
      (∀ i g j k, (x j / x k)^b * t i g j = t i g k) ∧
      (∀ j, Submodule.span (R j) (Set.range
        (fun p : ι × G => t p.1 p.2 j)) = M j) := by
  classical
  choose n hn using loc
  let b := (∑ p, n p) + 1
  let t := fun i g j => (x i / x j)^b * s i g
  have mem : ∀ i g j, t i g j ∈ M j := by
    intro i g j
    have le : n (i,g,j) ≤ b :=
      Nat.le_trans (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (i,g,j))) (Nat.le_succ _)
    obtain ⟨v, hv, he⟩ := hn (i,g,j)
    have eq : (x i / x j)^(n (i,g,j)) * s i g = v := by
      rw [mul_comm]
      exact (eq_div_iff (pow_ne_zero _ (div_ne_zero (hx i) (hx j)))).mp he
    change (x i / x j)^b * s i g ∈ M j
    rw [← Nat.sub_add_cancel le, pow_add, mul_assoc, eq]
    exact (M j).smul_mem
      (⟨_, (R j).pow_mem (ratio i j) (b - n (i,g,j))⟩ : R j) hv
  refine ⟨b, Nat.succ_pos _, t, fun _ _ _ => rfl, mem, ?_, ?_⟩
  · intro i g j k
    unfold t
    rw [← mul_assoc, ← mul_pow]
    have e : x j / x k * (x i / x j) = x i / x k := by
      have hj := hx j
      have hk := hx k
      field_simp
    rw [e]
  · intro j
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨p, rfl⟩
      exact mem _ _ _
    · rw [← gen j]
      apply Submodule.span_mono
      rintro _ ⟨g, rfl⟩
      exact ⟨(j,g), by simp [t, hx j]⟩

end Q473.LocalTwist
