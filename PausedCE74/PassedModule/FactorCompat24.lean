import FactorApplied24
import FieldOrig12
import Q473.ModelBridge.Coordinates
import Q473Plus.Lie.OrderAction

open scoped TensorProduct
namespace Q473Plus.Lie.Nearby
open Matrix Q473Plus.Lie.Primes

variable {d : ℕ} {R H : Type} [Ring R] [AddCommGroup H]
    (ρ : R →+* Module.End ℤ H) (base : H ≃ₗ[ℤ] (Fin d → ℤ))

theorem factorIntegral24 (z : R) :
    let D := (Pi.basisFun ℤ (Fin d)).map base.symm
    LinearMap.toMatrix D D (ρ z) = Q473.ModelBridge.matrixAction ρ base z := by
  intro D
  have rep (x : H) : (fun i => D.repr x i) = base x := by
    funext i
    simp [D]
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  change (LinearMap.toMatrix D D (ρ z)).mulVec v = (Q473.ModelBridge.matrixAction ρ base z).mulVec v
  have hv : (fun i => D.repr (base.symm v) i) = v :=
    (rep _).trans (base.apply_symm_apply v)
  conv_lhs => rw [← hv]
  rw [LinearMap.toMatrix_mulVec_repr]
  refine (rep (ρ z (base.symm v))).trans ?_
  simpa only [base.apply_symm_apply] using
    (Q473.ModelBridge.matrixAction_mulVec ρ base z (base.symm v)).symm

theorem factorCompat24 {h : ℕ} {μ D₀ : Fin h → ℕ}
    (C : ((Σ i, Fin (μ i) × Fin (D₀ i)) → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
    (splitMap : (ℂ ⊗[ℤ] R) →ₐ[ℂ] (∀ i, Matrix (Fin (D₀ i)) (Fin (D₀ i)) ℂ)) :
    let D := (Pi.basisFun ℤ (Fin d)).map base.symm
    (∀ z v, (LinearMap.toMatrix (D.baseChange ℂ) (D.baseChange ℂ)
      ((ρ z).baseChange ℂ)).mulVec (C v) =
      C (directBlock12 μ (splitMap ((1 : ℂ) ⊗ₜ[ℤ] z)) v)) →
    ∀ z : R, factorRep12 C (splitMap ((1 : ℂ) ⊗ₜ[ℤ] z)) =
      (Q473.ModelBridge.matrixAction ρ base z).map (Int.castRingHom ℂ) := by
  intro D act z
  refine (fieldCompat24 D (fun r => ρ r) C splitMap act z).trans ?_
  have eq : LinearMap.toMatrix D D (ρ z) = Q473.ModelBridge.matrixAction ρ base z :=
    factorIntegral24 ρ base z
  rw [← eq]
  let addInclusion : H →+ (ℂ ⊗[ℤ] H) :=
    { toFun := fun x => (1 : ℂ) ⊗ₜ[ℤ] x
      map_zero' := by simp
      map_add' := fun x y => TensorProduct.tmul_add _ _ _ }
  let inclusion := addInclusion.toIntLinearMap
  exact fieldOrig_matrix12 D (D.baseChange ℂ) inclusion
    (by intro a; change (1 : ℂ) ⊗ₜ[ℤ] D a = _; rw [Module.Basis.baseChange_apply]) (ρ z) ((ρ z).baseChange ℂ) (by intro x; change ((ρ z).baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℤ] x) = (1 : ℂ) ⊗ₜ[ℤ] (ρ z x); rw [LinearMap.baseChange_tmul])

end Q473Plus.Lie.Nearby



