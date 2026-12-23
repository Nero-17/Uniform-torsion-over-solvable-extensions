import s05_1312_torus_restrict

namespace Q473.CE74.Torus1312
open scoped TensorProduct
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : AddSubgroup V) [FiniteDimensional ℝ V] [DiscreteTopology L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ L)

def integralMatrix : liftable L →ₗ[ℤ] Matrix ι ι ℤ where
  toFun f := LinearMap.toMatrix b b (restriction L f)
  map_add' f g := by rw [map_add, map_add]
  map_smul' n f := by
    change LinearMap.toMatrix b b (restriction L (n • f)) =
      n • LinearMap.toMatrix b b (restriction L f)
    rw [map_zsmul, map_zsmul]

def realMatrixTensor :
    (ℝ ⊗[ℤ] (liftable L)) →ₗ[ℝ] Matrix ι ι ℝ where
  toFun x := (matrixEquivTensor ι ℤ ℝ).symm ((integralMatrix L b).lTensor ℝ x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' r x := by
    change (matrixEquivTensor ι ℤ ℝ).symm ((integralMatrix L b).lTensor ℝ (r • x)) =
      r • (matrixEquivTensor ι ℤ ℝ).symm ((integralMatrix L b).lTensor ℝ x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a f =>
      change (matrixEquivTensor ι ℤ ℝ).symm
        ((r * a) ⊗ₜ[ℤ] integralMatrix L b f) =
        r • (matrixEquivTensor ι ℤ ℝ).symm (a ⊗ₜ[ℤ] integralMatrix L b f)
      rw [matrixEquivTensor_apply_symm, matrixEquivTensor_apply_symm, mul_smul]
    | add x y hx hy =>
      rw [smul_add, map_add, map_add, hx, hy, map_add, map_add, smul_add]

theorem realMatrixTensor_tmul (r : ℝ) (f : liftable L) :
    realMatrixTensor L b (r ⊗ₜ[ℤ] f) =
      r • (LinearMap.toMatrix b b (restriction L f)).map (algebraMap ℤ ℝ) :=
  matrixEquivTensor_apply_symm ι ℤ ℝ r (integralMatrix L b f)

theorem realMatrixTensor_injective (span : Submodule.span ℝ (L : Set V) = ⊤) :
    Function.Injective (realMatrixTensor L b) := by
  have hi : Function.Injective (integralMatrix L b) := by
    intro f g h
    exact restriction_injective L span ((LinearMap.toMatrix b b).injective h)
  have ht : Function.Injective ((integralMatrix L b).lTensor ℝ) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hi
  exact (matrixEquivTensor ι ℤ ℝ).symm.injective.comp ht

end
end Q473.CE74.Torus1312
