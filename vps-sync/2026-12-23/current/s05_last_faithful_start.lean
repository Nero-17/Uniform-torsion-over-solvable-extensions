import s05_norm_pair_a
import s05_last_conditional

open Module Matrix InnerProductSpace
open scoped RealInnerProductSpace
namespace Q473.CE74

theorem faithful_start {m n : ℕ} {P : ℝ} (hm : 1 ≤ m) (hp : 1 ≤ P)
    {E V : Type*} [Ring E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : Basis (Fin n) ℤ E) (adj : E ≃ₗ[ℤ] E)
    (A : E →+* Matrix (Fin (2*m)) (Fin (2*m)) ℤ) (hA : Function.Injective A)
    (R : E →+* Matrix (Fin (2*m)) (Fin (2*m)) ℝ) (faithful : Function.Injective R)
    (U Q : Matrix (Fin (2*m)) (Fin (2*m)) ℝ) (inv : Q * U = 1)
    (basis : ∀ x, R x = U * (A x).map (Int.cast : ℤ → ℝ) * Q)
    (orth : ∀ x, R (adj x) = (R x)ᵀ)
    (f : E →ₗ[ℤ] V) (pair : ∀ x y, ⟪f x, f y⟫ = trace (R (adj x) * R y))
    (L : ℕ → ℝ) (first : IsLeast {r : ℝ | ∃ x : E, x ≠ 0 ∧ ‖f x‖ = r} (L 1))
    (nogap : ¬ ∃ i : ℕ, 1 ≤ i ∧ i < n ∧
      P^2 * max (L i) (Real.sqrt (2 * (m : ℝ))) < L (i+1)) :
    1 ≤ n ∧ n ≤ 4*m^2 ∧ L 1 ≤ Real.sqrt (2 * (m : ℝ)) ∧
    (∀ j, 1 ≤ j → j ≤ n →
      L j ≤ Real.sqrt (2 * (m : ℝ)) * P ^ (2 * (j - 1))) ∧
    L n ≤ Real.sqrt (2 * (m : ℝ)) * P ^ (2 * (4 * m ^ 2 - 1)) := by
  have one : (1 : E) ≠ 0 := by
    intro he
    let i : Fin (2*m) := ⟨0, by omega⟩
    have e := congrArg A he
    rw [map_one, map_zero] at e
    have bad := congrArg (fun M : Matrix (Fin (2*m)) (Fin (2*m)) ℤ => M i i) e
    simp at bad
  have hn : 1 ≤ n := by
    by_contra h
    have hz : n = 0 := by omega
    subst n
    apply one
    simpa using (b.sum_repr (1 : E)).symm
  have rank_bound : n ≤ 4*m^2 := by
    let φ := A.toAddMonoidHom.toIntLinearMap
    have hi : Function.Injective φ := hA
    have h := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_eq_card_basis b, Module.finrank_matrix] at h
    simp only [Fintype.card_fin, Module.finrank_self, mul_one] at h
    exact h.trans_eq (by ring)
  have unit := (Q473Plus.Norm1312.tracePair m adj A R faithful U Q inv basis orth).2.2
  have un : ‖f 1‖ = Real.sqrt (2 * (m : ℝ)) := by
    rw [← unit, ← pair, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have start : L 1 ≤ Real.sqrt (2 * (m : ℝ)) := first.2 ⟨1, one, un⟩
  refine ⟨hn, rank_bound, start, Q473.L1466.last_minimum m n P L hn rank_bound hp start ?_⟩
  intro i hi hin
  exact le_of_not_gt fun h => nogap ⟨i, hi, hin, h⟩

#print axioms faithful_start
end Q473.CE74
