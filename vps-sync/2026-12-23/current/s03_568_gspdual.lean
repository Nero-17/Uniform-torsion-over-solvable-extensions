import Mathlib

namespace Q473.CE74.GSpDual568

open Matrix

section Coordinate
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n R

def dualUnit (A : Mˣ) : Mˣ where
  val := (↑(A⁻¹) : M)ᵀ
  inv := (A : M)ᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]

theorem dual_relation (J : M) (hJ : J * J = -1) (A : Mˣ) (μ : Rˣ)
    (h : (A : M)ᵀ * J * (A : M) = (μ : R) • J) :
    (dualUnit A : M)ᵀ * J * (dualUnit A : M) = (↑(μ⁻¹) : R) • J := by
  let B : M := ↑(A⁻¹)
  have ab : (A : M) * B = 1 := Units.mul_inv A
  have ba : B * (A : M) = 1 := Units.inv_mul A
  have t : (A : M)ᵀ * Bᵀ = 1 := by
    rw [← Matrix.transpose_mul, ba, Matrix.transpose_one]
  have prod : (μ : R) • (J * (B * J * Bᵀ)) = -1 := by
    rw [← smul_mul_assoc, ← h, ← mul_assoc, ← mul_assoc,
      mul_assoc ((A : M)ᵀ * J) (A : M) B, ab, mul_one,
      mul_assoc (A : M)ᵀ J J, hJ, mul_neg_one, neg_mul, t]
  have eq : (↑(μ⁻¹) : R) • ((μ : R) • (J * (B * J * Bᵀ))) = (↑(μ⁻¹) : R) • (-1 : M) := congrArg (fun X : M => (↑(μ⁻¹) : R) • X) prod
  rw [smul_smul, Units.inv_mul, one_smul] at eq
  have e : J * (J * (B * J * Bᵀ)) = J * ((↑(μ⁻¹) : R) • (-1 : M)) := congrArg (fun X : M => J * X) eq
  rw [← mul_assoc, hJ, neg_one_mul, mul_smul_comm, mul_neg_one, smul_neg] at e
  change (Bᵀ)ᵀ * J * Bᵀ = _
  rw [Matrix.transpose_transpose]
  exact neg_inj.mp e

abbrev GSp (J : M) := {A : Mˣ // ∃ μ : Rˣ, (A : M)ᵀ * J * (A : M) = (μ : R) • J}

def dual (J : M) (hJ : J * J = -1) (A : GSp J) : GSp J :=
  ⟨dualUnit A.val, by
    obtain ⟨μ, h⟩ := A.property
    exact ⟨μ⁻¹, dual_relation J hJ A.val μ h⟩⟩

theorem involutive (J : M) (hJ : J * J = -1) : Function.Involutive (dual J hJ) := by
  intro A
  apply Subtype.ext
  apply Units.ext
  change ((A.val : M)ᵀ)ᵀ = (A.val : M)
  exact Matrix.transpose_transpose _
end Coordinate

section Product
variable {I W G : Type*} {R : I → Type*} [∀ i, CommRing (R i)]
    {n : I → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (J : ∀ i, Matrix (n i) (n i) (R i)) (hJ : ∀ i, J i * J i = -1)

def dualFamily (ρ : W → G → ∀ i, GSp (J i)) (a : W) (g : G) (i : I) : GSp (J i) :=
  dual (J i) (hJ i) (ρ a g i)

theorem onto (ρ : W → G → ∀ i, GSp (J i)) (a : W) (ha : Function.Surjective (ρ a)) :
    Function.Surjective (dualFamily J hJ ρ a) := by
  intro target
  obtain ⟨g, hg⟩ := ha (fun i => dual (J i) (hJ i) (target i))
  refine ⟨g, ?_⟩
  funext i
  unfold dualFamily
  rw [hg]
  exact involutive (J i) (hJ i) (target i)
end Product

end Q473.CE74.GSpDual568
