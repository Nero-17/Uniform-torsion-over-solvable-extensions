import Q473Plus.Lie.TraceSplit
namespace Q473Plus.Lie.Primes
open Q473Plus.Effect.Swap
variable {N K F : Type} [Fintype N] [DecidableEq N] [Field K] [CharZero K] [Field F] [CharZero F]
  {r g : ℕ}

theorem tensor_cast (K : Type) [Field K] [CharZero K]
    (e : Fin r → Matrix N N ℤ) (M : Matrix (Fin r) (Fin r) ℤ) (hm : M.det ≠ 0) :
    (algebraMap ℚ K).mapMatrix (integralTensor e ((Int.castRingHom ℚ).mapMatrix M)⁻¹) =
    integralTensor e ((Int.castRingHom K).mapMatrix M)⁻¹ := by
  have hu : IsUnit ((Int.castRingHom ℚ).mapMatrix M).det := by
    rw [← RingHom.map_det, isUnit_iff_ne_zero]
    change (M.det : ℚ) ≠ 0
    exact_mod_cast hm
  have eq : (algebraMap ℚ K).mapMatrix ((Int.castRingHom ℚ).mapMatrix M) =
      (Int.castRingHom K).mapMatrix M := by
    ext i j
    exact map_intCast (algebraMap ℚ K) (M i j)
  have inv : (algebraMap ℚ K).mapMatrix ((Int.castRingHom ℚ).mapMatrix M)⁻¹ =
      ((Int.castRingHom K).mapMatrix M)⁻¹ := by
    apply Eq.symm
    apply Matrix.inv_eq_left_inv
    rw [← eq,← map_mul,Matrix.nonsing_inv_mul _ hu,map_one]
  rw [← inv]
  ext ⟨i,j⟩ ⟨a,b⟩
  change algebraMap ℚ K (∑ t, (e t i a : ℚ) * ∑ k,
    (((Int.castRingHom ℚ).mapMatrix M)⁻¹ t k) * (e k j b : ℚ)) = _
  simp only [map_sum,map_mul,map_intCast]
  rfl

theorem swap_transfer (e : Fin r → Matrix N N ℤ)
    (M : Matrix (Fin r) (Fin r) ℤ) (hm : M.det ≠ 0)
    (poly : swapPoly (integralTensor e ((Int.castRingHom K).mapMatrix M)⁻¹) (2*g) = 0) :
    swapPoly (integralTensor e ((Int.castRingHom F).mapMatrix M)⁻¹) (2*g) = 0 := by
  rw [← tensor_cast K e M hm] at poly
  rw [← tensor_cast F e M hm]
  exact reduce_identity _ (algebraMap ℚ K).injective _ _ _ poly
end Q473Plus.Lie.Primes
