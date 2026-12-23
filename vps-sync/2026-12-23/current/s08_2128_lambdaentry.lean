import Mathlib
namespace Q473.Homotopy2128
theorem lambdaEntry {K I J : Type*} [Field K] [Fintype I]
    (v : AddValuation K (WithTop ℝ)) (s : ℝ) (hs : 1 ≤ s)
    (u u' : Matrix I J K) (l : I → K) (j : J)
    (hl : ∀ i, 0 ≤ v (l i))
    (hu : ∀ i k, ↑(-s) ≤ v (u i k))
    (hw : v (∑ i, l i * u i j) ≤ ↑s)
    (hc : ∀ i k, ↑(9*s) ≤ v (u' i k - u i k)) :
    v (∑ i, l i * u' i j) = v (∑ i, l i * u i j) ∧
    ∀ i k, ↑(-s) ≤ v (u' i k) := by
  have hsum : ↑(9*s) ≤ v (∑ i, l i * (u' i j - u i j)) := by
    apply v.map_le_sum
    intro i _
    rw [v.map_mul]
    exact (zero_add _).symm.le.trans (add_le_add (hl i) (hc i j))
  have hlt : (↑s : WithTop ℝ) < ↑(9*s) := WithTop.coe_lt_coe.mpr (by linarith)
  constructor
  · have e := v.map_add_eq_of_lt_left (lt_of_le_of_lt hw (hlt.trans_le hsum))
    rw [← Finset.sum_add_distrib] at e
    simp only [mul_sub] at e
    have cancel (x y : K) : x + (y - x) = y := by abel
    simpa only [cancel] using e
  · intro i k
    have hm : (↑(-s) : WithTop ℝ) ≤ ↑(9*s) := WithTop.coe_le_coe.mpr (by linarith)
    have e := v.map_le_add (hu i k) (hm.trans (hc i k))
    rwa [add_comm, sub_add_cancel] at e

#print axioms lambdaEntry
end Q473.Homotopy2128
