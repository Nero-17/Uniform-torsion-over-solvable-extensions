import Mathlib

noncomputable section
open scoped TensorProduct
namespace Q473.OrderTensorAction

variable {E H : Type*} [Ring E] [AddCommGroup H] [Module ℝ H]

def ι : E →+* ℚ ⊗[ℤ] E :=
  (Algebra.TensorProduct.includeRight : E →ₐ[ℤ] ℚ ⊗[ℤ] E).toRingHom

theorem ι_apply (e : E) : ι e = (1 : ℚ) ⊗ₜ[ℤ] e := rfl

def integral {A B : Type*} [Ring A] [Ring B] (f : A →+* B) : A →ₐ[ℤ] B where
  toRingHom := f
  commutes' z := by simp

def scalar : ℚ →+* Module.End ℝ H :=
  (algebraMap ℝ (Module.End ℝ H)).comp (Rat.castHom ℝ)

variable (U : E →+* Module.End ℝ H)

def ρ : (ℚ ⊗[ℤ] E) →+* Module.End ℝ H :=
  (Algebra.TensorProduct.lift (integral (scalar (H := H))) (integral U)
    (fun q e => Algebra.commutes (q : ℝ) (U e))).toRingHom

theorem pure_apply (q : ℚ) (e : E) :
    ρ U (q ⊗ₜ[ℤ] e) = (q : ℝ) • U e := by
  change algebraMap ℝ (Module.End ℝ H) (q : ℝ) * U e = _
  exact (Algebra.smul_def (q : ℝ) (U e)).symm

theorem restrict : (ρ U).comp ι = U := by
  apply RingHom.ext
  intro e
  rw [RingHom.comp_apply, ι_apply, pure_apply, Rat.cast_one, one_smul]

theorem unique (f : (ℚ ⊗[ℤ] E) →+* Module.End ℝ H) (hf : f.comp ι = U) :
    f = ρ U := by
  let j : ℚ →+* ℚ ⊗[ℤ] E :=
    (Algebra.TensorProduct.includeLeft : ℚ →ₐ[ℤ] ℚ ⊗[ℤ] E).toRingHom
  have hj : f.comp j = (ρ U).comp j := Subsingleton.elim _ _
  have hi : f.comp ι = (ρ U).comp ι := hf.trans (restrict U).symm
  apply RingHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul q e =>
    have h : q ⊗ₜ[ℤ] e = j q * ι e := by
      change q ⊗ₜ[ℤ] e = (q ⊗ₜ[ℤ] (1 : E)) * ((1 : ℚ) ⊗ₜ[ℤ] e)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hq : f (j q) = ρ U (j q) := DFunLike.congr_fun hj q
    have he : f (ι e) = ρ U (ι e) := DFunLike.congr_fun hi e
    rw [h, map_mul, map_mul, hq, he]

end Q473.OrderTensorAction
