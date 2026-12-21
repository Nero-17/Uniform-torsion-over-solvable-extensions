import Q473VolumePointLoss
open Module
namespace Q473Plus.Cad

/-- The filtration need not group its simple factors by closed point. -/
theorem volume_point_filtered_sections {K : Type*} [Field K]
    {C : Type*} [Fintype C] (L : C → Type*) [∀ c, Field (L c)]
    [∀ c, Algebra K (L c)] [∀ c, FiniteDimensional K (L c)]
    (length : C → ℕ) (n : ℕ) (labels : Fin n ≃ Σ c, Fin (length c))
    (V : ℕ → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)] (start : finrank K (V 0) = 0)
    (quot : ∀ i : Fin n, V (i.val + 1) →ₗ[K] L (labels i).1)
    (onto : ∀ i, Function.Surjective (quot i))
    (exactStep : ∀ i, LinearMap.ker (quot i) ≃ₗ[K] V i.val)
    (p : Polynomial ℝ) (deg : p.natDegree = 0) (m : ℝ)
    (sample : p.eval m = (finrank K (V n) : ℝ)) :
    finrank K (V n) = ∑ c, length c * finrank K (L c) ∧
    ((0 : ℕ).factorial : ℝ) * p.coeff 0 =
      ((∑ c, length c * finrank K (L c) : ℕ) : ℝ) := by
  classical
  have step (i : Fin n) :
      finrank K (V (i.val + 1)) = finrank K (V i.val) + finrank K (L (labels i).1) := by
    have h := (quot i).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (onto i), finrank_top,
      (exactStep i).finrank_eq, Nat.add_comm] at h
    exact h.symm
  have partialDim (j : ℕ) (hj : j ≤ n) :
      finrank K (V j) = ∑ i : Fin j, finrank K (L (labels (Fin.castLE hj i)).1) := by
    induction j with
    | zero => simpa using start
    | succ j ih =>
      rw [Fin.sum_univ_castSucc]
      exact (step ⟨j, hj⟩).trans (congrArg (fun x => x +
        finrank K (L (labels ⟨j, hj⟩).1)) (ih (Nat.le_of_succ_le hj)))
  have total : finrank K (V n) = ∑ c, length c * finrank K (L c) := by
    calc
      _ = ∑ i : Fin n, finrank K (L (labels i).1) := partialDim n le_rfl
      _ = ∑ a : Σ c, Fin (length c), finrank K (L a.1) :=
        Fintype.sum_equiv labels _ _ (fun _ => rfl)
      _ = _ := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun c _ => ?_
        change (∑ _ : Fin (length c), finrank K (L c)) = length c * finrank K (L c)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨total, volume_point_boundary_lead (K := K) (S := V n) L length
    (LinearEquiv.ofFinrankEq (V n) (∀ c, Fin (length c) → L c) ?_) p deg m sample⟩
  rw [total, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

#print axioms volume_point_filtered_sections
end Q473Plus.Cad

