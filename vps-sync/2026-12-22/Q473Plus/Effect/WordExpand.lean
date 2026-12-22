import Mathlib

namespace Q473Plus.Effect
open MvPolynomial

theorem wordExpand {Ω : Type*} [Field Ω] {d r : ℕ} (v : Fin d → Fin r → Ω) :
    (∏ i, (∑ j, C (v i j) * X j)) =
      ∑ w : Fin d → Fin r, C (∏ i, v i (w i)) * ∏ i, X (w i) := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.prod_mul_distrib,map_prod]

end Q473Plus.Effect

