import Mathlib

namespace Q473.Homotopy2138

theorem coord_den {K R M I : Type*} [Field K] [Ring R] [AddCommGroup M]
    [Module K M] [Module R M] [Fintype I]
    (v : AddValuation K (WithTop ℝ)) (O : Subring K)
    (hO : ∀ x : K, x ∈ O ↔ 0 ≤ v x)
    (p : O) (hp : v (p : K) = ↑(1 : ℝ)) (s : ℕ)
    (L : Submodule R M) (b : I → M) (hb : ∀ i, b i ∈ L)
    (U : Matrix I (Fin 3) K) (hu : ∀ i j, ↑(-(s : ℝ)) ≤ v (U i j))
    (j : Fin 3) :
    ∃ a : I → O, (∀ i, (a i : K) = (p : K)^s * U i j) ∧
      (p : K)^s • (∑ i, U i j • b i) ∈ Submodule.span O (L : Set M) ∧
      ∀ φ : M →ₗ[K] K, φ (∑ i, U i j • b i) = ∑ i, φ (b i) * U i j := by
  have hm (i : I) : (p : K)^s * U i j ∈ O := by
    rw [hO, v.map_mul, v.map_pow, hp, ← WithTop.coe_nsmul]
    refine le_trans ?_ (add_le_add le_rfl (hu i j))
    rw [← WithTop.coe_add, nsmul_eq_mul, mul_one, add_neg_cancel, WithTop.coe_zero]
  let a : I → O := fun i => ⟨_, hm i⟩
  refine ⟨a, fun _ => rfl, ?_, ?_⟩
  · rw [Finset.smul_sum]
    apply Submodule.sum_mem
    intro i _
    rw [smul_smul]
    exact (Submodule.span O (L : Set M)).smul_mem (a i)
      (Submodule.subset_span (hb i))
  · intro φ
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, mul_comm]

end Q473.Homotopy2138

