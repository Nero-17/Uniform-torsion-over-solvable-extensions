import Mathlib

open TensorProduct Module

theorem s05_1312_real_matrix {ι L : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup L] [Module ℤ L] (b : Basis ι ℤ L)
    (c : Basis ι ℝ (ℝ ⊗[ℤ] L)) :
    ∃ P Q : Matrix ι ι ℝ, P * Q = 1 ∧ Q * P = 1 ∧
      ∀ f : L →ₗ[ℤ] L, LinearMap.toMatrix c c (f.baseChange ℝ) =
        P * (LinearMap.toMatrix b b f).map (Int.cast : ℤ → ℝ) * Q := by
  let d := b.baseChange ℝ
  let e : (ℝ ⊗[ℤ] L) →ₗ[ℝ] (ℝ ⊗[ℤ] L) := LinearMap.id
  refine ⟨LinearMap.toMatrix d c e, LinearMap.toMatrix c d e, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_comp c d c e e]
    change LinearMap.toMatrix c c LinearMap.id = 1
    exact LinearMap.toMatrix_id c
  · rw [← LinearMap.toMatrix_comp d c d e e]
    change LinearMap.toMatrix d d LinearMap.id = 1
    exact LinearMap.toMatrix_id d
  · intro f
    have hd : LinearMap.toMatrix d d (f.baseChange ℝ) =
        (LinearMap.toMatrix b b f).map (Int.cast : ℤ → ℝ) := by
      ext i j
      simp [d, LinearMap.toMatrix_apply, zsmul_eq_mul]
    rw [← hd, ← LinearMap.toMatrix_comp d d c e (f.baseChange ℝ),
      ← LinearMap.toMatrix_comp c d c (e.comp (f.baseChange ℝ)) e]
    simp [e]
