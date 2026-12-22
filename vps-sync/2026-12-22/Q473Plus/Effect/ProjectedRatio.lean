import Q473Plus.Effect.AffineEquationProjector
import Q473Plus.Effect.FrameRatio
namespace Q473Plus.Effect.Payload
open Module Matrix
variable {F M : Type} [Field F] [AddCommGroup M] [Module F M] {n m : ℕ}

theorem sampled_determinant (b : Basis (Fin m) F M) (t : M →ₗ[F] (Fin m → F))
    (w : Fin m → M) :
    (Matrix.of fun i j => t (w j) i).det =
      (Matrix.of fun i j => t (b j) i).det * b.det w := by
  have eq : (Matrix.of fun i j => t (w j) i) =
      (Matrix.of fun i j => t (b j) i) * b.toMatrix w := by
    ext i j
    have h := congrFun (congrArg t (b.sum_repr (w j))) i
    simpa only [Matrix.of_apply,Matrix.mul_apply,Basis.toMatrix_apply,map_sum,map_smul,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,mul_comm] using h.symm
  rw [eq,Matrix.det_mul,Basis.det_apply]

def projectedRatio (P : Matrix (Fin n) (Fin n) F) (σ : Fin m → Fin n)
    (a : Fin m → Fin n → F) : F :=
  (Matrix.of fun i j => ∑ k, a j k * P (σ i) k).det /
    (Matrix.of fun i j => P (σ i) (σ j)).det

theorem projectedRatio_correct (P : Matrix (Fin n) (Fin n) F) (σ : Fin m → Fin n)
    (a : Fin m → Fin n → F) (v : Fin n → M) (t : M →ₗ[F] (Fin n → F))
    (coeff : ∀ i j, t (v j) i = P i j)
    (b : Basis (Fin m) F M) (hb : ∀ j, b j = v (σ j))
    (nz : (Matrix.of fun i j => P (σ i) (σ j)).det ≠ 0)
    (w : Fin m → M) (hw : ∀ j, w j = ∑ k, a j k • v k) :
    projectedRatio P σ a = b.det w := by
  let s := LinearMap.pi fun i => (LinearMap.proj (σ i)).comp t
  have h := sampled_determinant b s w
  have e : (Matrix.of fun i j => s (w j) i) =
      (Matrix.of fun i j => ∑ k, a j k * P (σ i) k) := by
    ext i j
    change t (w j) (σ i) = _
    simp [hw,Finset.sum_apply,coeff]
  have d : (Matrix.of fun i j => s (b j) i) =
      (Matrix.of fun i j => P (σ i) (σ j)) := by
    ext i j
    change t (b j) (σ i) = _
    rw [hb,coeff]; rfl
  rw [e,d] at h
  exact (div_eq_iff nz).mpr (h.trans (mul_comm _ _))
end Q473Plus.Effect.Payload
