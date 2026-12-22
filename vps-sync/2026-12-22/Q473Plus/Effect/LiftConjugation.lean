import Mathlib
namespace Q473Plus.Effect.Atlas.Query
open Matrix
variable {Ω I : Type} [Field Ω] {r : ℕ}

private theorem lift_conj_mul (P Q A B : Matrix (Fin r) (Fin r) Ω) (h : Q * P = 1) :
    P * A * Q * (P * B * Q) = P * (A * B) * Q := by
  calc
    _ = P * A * (Q * P) * B * Q := by simp only [mul_assoc]
    _ = _ := by rw [h, mul_one, mul_assoc P A B]

theorem lift_conjugation (F : (Matrix (Fin r) (Fin r) Ω)ˣ)
    (U : I → Matrix (Fin r) (Fin r) Ω) (B : I → (Matrix (Fin r) (Fin r) Ω)ˣ)
    (scalar : I → I → Ω)
    (inverse : ∀ i, (B i).val * (U i)ᵀ = 1)
    (commute : ∀ i j, U i * U j = scalar i j • (U j * U i)) :
    let U' := fun i => (F⁻¹).valᵀ * U i * F.valᵀ
    let B' := fun i => F * B i * F⁻¹
    (∀ i, (B' i).val * (U' i)ᵀ = 1) ∧
    (∀ i j, U' i * U' j = scalar i j • (U' j * U' i)) := by
  have h : (F⁻¹).val * F.val = 1 := F.inv_val
  have ht : F.valᵀ * (F⁻¹).valᵀ = 1 := by
    rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  constructor
  · intro i
    change F.val * (B i).val * (F⁻¹).val * ((F⁻¹).valᵀ * U i * F.valᵀ)ᵀ = 1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, ← mul_assoc F.val (U i)ᵀ (F⁻¹).val,
      lift_conj_mul _ _ _ _ h, inverse, mul_one]
    exact F.val_inv
  · intro i j
    change (F⁻¹).valᵀ * U i * F.valᵀ * ((F⁻¹).valᵀ * U j * F.valᵀ) =
      scalar i j • ((F⁻¹).valᵀ * U j * F.valᵀ * ((F⁻¹).valᵀ * U i * F.valᵀ))
    rw [lift_conj_mul _ _ _ _ ht, lift_conj_mul _ _ _ _ ht, commute i j,
      mul_smul_comm, smul_mul_assoc]
end Q473Plus.Effect.Atlas.Query

