import s05_norm_pair_a
import s05_last_conditional
import s05_delta_exact_trace

open Module Matrix InnerProductSpace
open scoped RealInnerProductSpace
namespace Q473.CE74

theorem delta_order_trace {m n : ℕ} {P : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (rank_bound : n ≤ 4*m^2) (hp : 1 ≤ P)
    {E V : Type*} [Ring E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hd : finrank ℝ V = n)
    (b : Basis (Fin n) ℤ E) (adj : E ≃ₗ[ℤ] E)
    (A : E →+* Matrix (Fin (2*m)) (Fin (2*m)) ℤ)
    (R : E →+* Matrix (Fin (2*m)) (Fin (2*m)) ℝ)
    (faithful : Function.Injective R)
    (U Q : Matrix (Fin (2*m)) (Fin (2*m)) ℝ) (inv : Q * U = 1)
    (basis : ∀ x, R x = U * (A x).map (Int.cast : ℤ → ℝ) * Q)
    (orth : ∀ x, R (adj x) = (R x)ᵀ)
    (f : E →ₗ[ℤ] V) (pair : ∀ x y, ⟪f x, f y⟫ = trace (R (adj x) * R y))
    (L : ℕ → ℝ) (first : L 1 ≤ ‖f 1‖)
    (step : ∀ i, 1 ≤ i → i < n →
      L (i+1) ≤ P^2 * max (L i) (Real.sqrt (2 * (m : ℝ))))
    (attained : ∃ w : Fin n → E, LinearIndependent ℤ w ∧ ∀ i, ‖f (w i)‖ ≤ L n) :
    let D : Matrix (Fin n) (Fin n) ℤ := fun i j => trace (A (b i) * A (b j))
    (↑|D.det| : ℝ) ≤ (2 * (m : ℝ) * P ^ (4 * (4*m^2-1))) ^ (4*m^2) := by
  intro D
  obtain ⟨tp, _, unit⟩ := Q473Plus.Norm1312.tracePair m adj A R faithful U Q inv basis orth
  have un : ‖f 1‖ = Real.sqrt (2 * (m : ℝ)) := by
    rw [← unit, ← pair, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have last := (Q473.L1466.last_minimum m n P L hn rank_bound hp
    (first.trans_eq un) step).2
  obtain ⟨w, hw, hs⟩ := attained
  let S : (Matrix (Fin n) (Fin n) ℤ)ˣ :=
    { val := LinearMap.toMatrix b b adj.toLinearMap
      inv := LinearMap.toMatrix b b adj.symm.toLinearMap
      val_inv := by
        rw [← LinearMap.toMatrix_comp]
        have e : adj.toLinearMap.comp adj.symm.toLinearMap = LinearMap.id := by
          apply LinearMap.ext
          intro x
          exact adj.apply_symm_apply _
        rw [e, LinearMap.toMatrix_id]
      inv_val := by
        rw [← LinearMap.toMatrix_comp]
        have e : adj.symm.toLinearMap.comp adj.toLinearMap = LinearMap.id := by
          apply LinearMap.ext
          intro x
          exact adj.symm_apply_apply _
        rw [e, LinearMap.toMatrix_id] }
  have hb (i j : Fin n) : ⟪f (b i), f (b j)⟫ = ((D * S.val) i j : ℝ) := by
    let g : E →+ ℤ :=
      { toFun := fun x => trace (A (b i) * A x)
        map_zero' := by simp
        map_add' := by intro x y; rw [map_add, mul_add, Matrix.trace_add] }
    have eg : g (adj (b j)) = (D * S.val) i j := by
      calc
        g (adj (b j)) = g (∑ k, b.repr (adj (b j)) k • b k) := by rw [b.sum_repr]
        _ = (D * S.val) i j := by
          rw [map_sum, Matrix.mul_apply]
          apply Finset.sum_congr rfl
          intro k _
          rw [map_zsmul, zsmul_eq_mul, mul_comm]
          simp only [S, LinearMap.toMatrix_apply] <;> rfl
    rw [real_inner_comm, pair, tp, Matrix.trace_mul_comm, ← eg]
    change (g (adj (b j))) • (1 : ℝ) = _
    simp
  exact delta_exact_trace hm rank_bound hp hd b D S f hb w hw
    (fun i => (hs i).trans last)

end Q473.CE74
