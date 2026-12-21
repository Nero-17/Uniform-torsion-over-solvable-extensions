import GCochain
import Mathlib.LinearAlgebra.Prod

namespace Q473.CE74

variable {K L : Type*} [Field K] [LieRing L] [Module K L]

/-- The splitting error on the actual curvature equals the residual after
the linear Newton correction. The triple is ordered (f,H), (H,e), (e,f). -/
theorem whitehead_curvature_residual (e f H : L)
    (D P : (L × L × L) →ₗ[K] (L × L × L))
    (Q : L →ₗ[K] (L × L × L)) :
    let R := (⁅f,H⁆ - (f + f), ⁅H,e⁆ - (e + e), ⁅e,f⁆ - H)
    D (P R) + Q (⁅e,R.1⁆ + ⁅f,R.2.1⁆ + ⁅H,R.2.2⁆) - R =
      D (P R) - R := by
  dsimp only
  rw [bianchi_sl2, map_zero, add_zero]

/-- At an exact splitting the same correction solves the linearized equation. -/
theorem whitehead_curvature_correction (e f H : L)
    (D P : (L × L × L) →ₗ[K] (L × L × L))
    (Q : L →ₗ[K] (L × L × L))
    (split : ∀ a b c : L, D (P (a,b,c)) + Q (⁅e,a⁆ + ⁅f,b⁆ + ⁅H,c⁆) = (a,b,c)) :
    let R := (⁅f,H⁆ - (f + f), ⁅H,e⁆ - (e + e), ⁅e,f⁆ - H)
    D (-P R) = -R := by
  intro R
  have h := whitehead_curvature_residual e f H D P Q
  change D (P R) + Q (⁅e,R.1⁆ + ⁅f,R.2.1⁆ + ⁅H,R.2.2⁆) - R = D (P R) - R at h
  have hs : D (P R) + Q (⁅e,R.1⁆ + ⁅f,R.2.1⁆ + ⁅H,R.2.2⁆) = R := split R.1 R.2.1 R.2.2
  rw [hs, sub_self] at h
  rw [map_neg, sub_eq_zero.mp h.symm]

end Q473.CE74

