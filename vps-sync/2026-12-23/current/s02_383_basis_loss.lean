import Mathlib

namespace Q473.BasisLoss383
variable {p : ℕ} [Fact p.Prime] {ι S : Type*} [Fintype ι]
  [AddCommGroup S] [Module ℚ_[p] S]

private lemma sum_bound (f : ι → ℚ_[p]) (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ i, ‖f i‖ ≤ d) : ‖∑ i, f i‖ ≤ d := by
  classical
  suffices ∀ s : Finset ι, ‖∑ i ∈ s, f i‖ ≤ d from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hd
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (Padic.nonarchimedean _ _).trans (max_le (h i) ih)

theorem basis_loss (b : Module.Basis ι ℚ_[p] S)
    (B : S →ₗ[ℚ_[p]] S →ₗ[ℚ_[p]] S) :
    ∃ c : ℕ, ∀ (r s : ℤ) (x y : S),
      (∀ i, ‖b.coord i x‖ ≤ ‖(p : ℚ_[p]) ^ r‖) →
      (∀ i, ‖b.coord i y‖ ≤ ‖(p : ℚ_[p]) ^ s‖) →
      ∀ k, ‖b.coord k (B x y)‖ ≤ ‖(p : ℚ_[p]) ^ (r+s-(c : ℤ))‖ := by
  classical
  let F : ι × ι × ι → ℝ := fun a => ‖b.coord a.1 (B (b a.2.1) (b a.2.2))‖
  obtain ⟨d, hd⟩ := (Set.finite_range F).bddAbove
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hgt : 1 < ‖(p : ℚ_[p])‖⁻¹ :=
    (one_lt_inv₀ (norm_pos_iff.mpr hp)).mpr Padic.norm_p_lt_one
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt d hgt
  have ub (k i j : ι) :
      ‖b.coord k (B (b i) (b j))‖ ≤ ‖(p : ℚ_[p]) ^ (-(c : ℤ))‖ := by
    rw [zpow_neg, zpow_natCast, norm_inv, norm_pow, ← inv_pow]
    exact (show F (k,i,j) ≤ d from hd (Set.mem_range_self _)).trans hc.le
  refine ⟨c, ?_⟩
  intro r s x y hx hy k
  have expn : b.coord k (B x y) =
      ∑ i, ∑ j, b.repr x i * (b.repr y j * b.coord k (B (b i) (b j))) := by
    calc
      _ = b.coord k (B (∑ i, b.repr x i • b i) (∑ j, b.repr y j • b j)) := by
        rw [b.sum_repr, b.sum_repr]
      _ = _ := by
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
          Finset.smul_sum, smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        exact mul_left_comm _ _ _
  rw [expn]
  refine sum_bound _ _ (norm_nonneg _) fun i => sum_bound _ _ (norm_nonneg _) fun j => ?_
  rw [norm_mul, norm_mul, sub_eq_add_neg, add_assoc, zpow_add₀ hp, zpow_add₀ hp,
    norm_mul, norm_mul]
  have hi : ‖b.repr x i‖ ≤ ‖(p : ℚ_[p]) ^ r‖ := hx i
  have hj : ‖b.repr y j‖ ≤ ‖(p : ℚ_[p]) ^ s‖ := hy j
  exact mul_le_mul hi (mul_le_mul hj (ub k i j) (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

end Q473.BasisLoss383
