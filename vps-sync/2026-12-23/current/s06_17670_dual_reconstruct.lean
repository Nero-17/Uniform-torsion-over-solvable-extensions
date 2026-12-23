import Mathlib

namespace Q473.Dual17670

theorem reconstruct {k A ι : Type*} [Field k] [Ring A] [Algebra k A]
    [Fintype ι] [DecidableEq ι]
    (tr : A →ₗ[k] k) (cyc : ∀ a b, tr (a * b) = tr (b * a))
    (e : Module.Basis ι k A) (d : ι → A)
    (dual : ∀ i j, tr (e i * d j) = if i = j then 1 else 0) (x : A) :
    (∑ i, tr (x * d i) • e i) = x ∧ (∑ i, tr (e i * x) • d i) = x := by
  have coord (y : A) (j : ι) : tr (y * d j) = e.repr y j := by
    calc
      tr (y * d j) = tr ((∑ i, e.repr y i • e i) * d j) := by
        rw [e.sum_repr]
      _ = e.repr y j := by
        simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul, dual]
        simp [mul_ite]
  have first (y : A) : (∑ i, tr (y * d i) • e i) = y := by
    simp_rw [coord]
    exact e.sum_repr y
  refine ⟨first x, ?_⟩
  apply e.repr.injective
  ext j
  rw [← coord, ← coord]
  calc
    _ = ∑ i, tr (e i * x) * tr (d i * d j) := by
      simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
    _ = tr ((∑ i, tr (d j * d i) • e i) * x) := by
      simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [cyc (d i) (d j), mul_comm]
    _ = tr (x * d j) := by rw [first, cyc]

end Q473.Dual17670
