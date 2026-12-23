import Mathlib

open MvPolynomial
open scoped NNRat

namespace Q473.Grid1623

noncomputable def matrixAt {n r : ℕ} (A : Fin n → Matrix (Fin r) (Fin r) ℤ)
    (x : Fin n → ℚ) : Matrix (Fin r) (Fin r) ℚ :=
  Matrix.of fun i j => ∑ k, x k * (A k i j : ℚ)

theorem grid {n r : ℕ} (A : Fin n → Matrix (Fin r) (Fin r) ℤ)
    (x : Fin n → ℚ) (hx : (matrixAt A x).det ≠ 0) :
    ∃ y : Fin n → ℚ, (∀ i, y i ∈ (Finset.range (r+1)).image (Nat.cast : ℕ → ℚ)) ∧
      (matrixAt A y).det ≠ 0 := by
  classical
  let L : Fin r → Fin r → MvPolynomial (Fin n) ℚ :=
    fun i j => ∑ k, X k * C (A k i j : ℚ)
  let p : MvPolynomial (Fin n) ℚ := ∑ σ : Equiv.Perm (Fin r),
    C (((Equiv.Perm.sign σ : ℤ) : ℚ)) * ∏ i, L (σ i) i
  have ev (y : Fin n → ℚ) : eval y p = (matrixAt A y).det := by
    simp [p, L, Matrix.det_apply', matrixAt, map_sum, map_prod]
  have pn : p ≠ 0 := by
    intro h
    apply hx
    rw [← ev, h, map_zero]
  have ld (i j : Fin r) : (L i j).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, add_zero]; simp)
  have pd : p.totalDegree ≤ r := by
    apply totalDegree_finsetSum_le
    intro σ _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    exact (Finset.sum_le_sum (fun i _ => ld (σ i) i)).trans (by simp)
  let S := (Finset.range (r+1)).image (Nat.cast : ℕ → ℚ)
  have sc : S.card = r+1 := by
    rw [Finset.card_image_of_injective _ (Nat.cast_injective (R := ℚ)), Finset.card_range]
  by_contra! h
  have z := schwartz_zippel_totalDegree pn S
  have hf : (Fintype.piFinset (fun _ : Fin n => S)).filter (fun y => eval y p = 0) =
      Fintype.piFinset (fun _ : Fin n => S) := by
    apply Finset.filter_true_of_mem
    intro y hy
    rw [ev]
    exact h y (Fintype.mem_piFinset.mp hy)
  rw [hf, Fintype.card_piFinset] at z
  have sp : (0 : ℚ≥0) < S.card := by rw [sc]; positivity
  have z' : (1 : ℚ≥0) ≤ p.totalDegree / S.card := by
    simpa [Finset.prod_const, div_self (pow_ne_zero n sp.ne')] using z
  have le := (le_div_iff₀ sp).mp z'
  rw [one_mul, sc] at le
  have bad : r + 1 ≤ p.totalDegree := by exact_mod_cast le
  omega

end Q473.Grid1623
