import Q473Plus.Surface.ResidualStandard
import Q473Plus.Surface.BlockReindex
import Q473.PrimeBridge.LevelOne

noncomputable section
namespace Q473Plus.Surface.Residual782
open Matrix

variable (ℓ : ℕ) [Fact ℓ.Prime]

def scalar : ZMod (ℓ ^ 1) ≃+* ZMod ℓ := ZMod.ringEquivCongr (pow_one ℓ)

theorem scalar_reduce (a : ℤ_[ℓ]) :
    scalar ℓ (PadicInt.toZModPow 1 a) = PadicInt.toZMod a :=
  Q473.PrimeBridge.levelOne_reduction a

def pointwise : (Fin 4 → ZMod (ℓ ^ 1)) ≃+ (Fin 4 → ZMod ℓ) where
  toFun x i := scalar ℓ (x i)
  invFun y i := (scalar ℓ).symm (y i)
  left_inv x := funext fun i => (scalar ℓ).symm_apply_apply (x i)
  right_inv y := funext fun i => (scalar ℓ).apply_symm_apply (y i)
  map_add' x y := funext fun i => map_add (scalar ℓ) (x i) (y i)

def E : Space (ZMod (ℓ ^ 1)) ≃+ (Fin 2 ⊕ Fin 2 → ZMod ℓ) :=
  ((fourHalves _).symm.toAddEquiv.trans (pointwise ℓ)).trans
    (blockVector (ZMod ℓ) 2).toAddEquiv

private theorem transport (A : Matrix (Fin 4) (Fin 4) ℤ_[ℓ])
    (v : Fin 4 → ZMod (ℓ ^ 1)) :
    pointwise ℓ ((PadicInt.toZModPow 1).mapMatrix A *ᵥ v) =
      PadicInt.toZMod.mapMatrix A *ᵥ pointwise ℓ v := by
  funext i
  change scalar ℓ (∑ k, PadicInt.toZModPow 1 (A i k) * v k) =
    ∑ k, PadicInt.toZMod (A i k) * scalar ℓ (v k)
  simp only [map_sum, map_mul, scalar_reduce]

variable {L : Type*} [Group L] (j : L →* Matrix.GeneralLinearGroup (Fin 4) ℤ_[ℓ])

theorem vector_action (g : L) (x : Space (ZMod (ℓ ^ 1))) :
    letI := halvesAction (PadicInt.toZModPow 1) j
    E ℓ (g • x) = blockVector (ZMod ℓ) 2
      (PadicInt.toZMod.mapMatrix (j g).val *ᵥ (blockVector (ZMod ℓ) 2).symm (E ℓ x)) := by
  letI := halvesAction (PadicInt.toZModPow 1) j
  let v := (fourHalves (ZMod (ℓ ^ 1))).symm x
  change blockVector (ZMod ℓ) 2 (pointwise ℓ ((fourHalves (ZMod (ℓ ^ 1))).symm
    (fourHalves _ ((PadicInt.toZModPow 1).mapMatrix (j g).val *ᵥ v)))) =
    blockVector (ZMod ℓ) 2 (PadicInt.toZMod.mapMatrix (j g).val *ᵥ
      (blockVector (ZMod ℓ) 2).symm (blockVector (ZMod ℓ) 2 (pointwise ℓ v)))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, transport]

theorem matrix_action (g : L) (x : Space (ZMod (ℓ ^ 1))) :
    letI := halvesAction (PadicInt.toZModPow 1) j
    E ℓ (g • x) = blockMatrix (ZMod ℓ) 2 (PadicInt.toZMod.mapMatrix (j g).val) *ᵥ E ℓ x := by
  letI := halvesAction (PadicInt.toZModPow 1) j
  refine (vector_action ℓ j g x).trans ?_
  rw [blockMatrix_mulVec, LinearEquiv.apply_symm_apply]

end Q473Plus.Surface.Residual782
