import Mathlib

namespace Q473.RiemannStructure
open Matrix

variable {ι : Type*} [Fintype ι]

theorem skew_of_alternating (B : Matrix ι ι ℝ)
    (h : ∀ x : ι → ℝ, x ⬝ᵥ (B *ᵥ x) = 0) : Bᵀ = -B := by
  classical
  have pair (x y : ι → ℝ) : x ⬝ᵥ (B *ᵥ y) = -(y ⬝ᵥ (B *ᵥ x)) := by
    have e := h (x + y)
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add] at e
    linarith [h x, h y]
  ext i j
  have hij := pair (Pi.single j 1) (Pi.single i 1)
  simp only [mulVec_single_one, single_dotProduct, one_mul] at hij
  exact hij

theorem pullback [DecidableEq ι] (μ J T : Matrix ι ι ℝ)
    (halt : ∀ x : ι → ℝ, x ⬝ᵥ (μ *ᵥ x) = 0)
    (hinv : Jᵀ * μ * J = μ) (hcomm : T * J = J * T) :
    let B := Tᵀ * μ * T
    (∀ x : ι → ℝ, x ⬝ᵥ (B *ᵥ x) = 0) ∧
    Jᵀ * B * J = B ∧ (J ^ 2 = -1 → (B * J)ᵀ = B * J) := by
  intro B
  have ha : ∀ x : ι → ℝ, x ⬝ᵥ (B *ᵥ x) = 0 := by
    intro x
    unfold B
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    exact halt (T *ᵥ x)
  have hc : Jᵀ * Tᵀ = Tᵀ * Jᵀ := by
    simpa only [transpose_mul] using congrArg Matrix.transpose hcomm
  have hi : Jᵀ * B * J = B := by
    unfold B
    calc
      _ = (Jᵀ * Tᵀ) * μ * (T * J) := by simp only [Matrix.mul_assoc]
      _ = (Tᵀ * Jᵀ) * μ * (J * T) := by rw [hc, hcomm]
      _ = Tᵀ * (Jᵀ * μ * J) * T := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hinv]
  refine ⟨ha, hi, ?_⟩
  intro hs
  rw [pow_two] at hs
  have e := congrArg (fun M : Matrix ι ι ℝ => M * J) hi
  change Jᵀ * B * J * J = B * J at e
  rw [Matrix.mul_assoc (Jᵀ * B) J J, hs, mul_neg, mul_one] at e
  rw [transpose_mul, skew_of_alternating B ha, mul_neg]
  exact e

end Q473.RiemannStructure
