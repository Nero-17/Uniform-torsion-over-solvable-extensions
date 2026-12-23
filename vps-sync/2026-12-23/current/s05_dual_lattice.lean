import Mathlib

namespace Q473.CE74
open Matrix

theorem dual_lattice {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℤ) (T : Matrix n n ℚ)
    (hM : M.det = 1) (hT : T.det = 1)
    (hint : ∀ i j, ∃ z : ℤ, (z : ℚ) =
      (Tᵀ * (Int.castRingHom ℚ).mapMatrix M * T) i j) :
    ∃ B : Matrix n n ℤ,
      (Int.castRingHom ℚ).mapMatrix B = Tᵀ * (Int.castRingHom ℚ).mapMatrix M * T ∧
      B.det = 1 ∧
      ∃ e : (n → ℤ) ≃ₗ[ℤ] Module.Dual ℤ (n → ℤ),
        ∀ x y, e x y = x ⬝ᵥ (B *ᵥ y) := by
  classical
  choose b hb using hint
  let B : Matrix n n ℤ := Matrix.of b
  have hB : (Int.castRingHom ℚ).mapMatrix B =
      Tᵀ * (Int.castRingHom ℚ).mapMatrix M * T := by
    ext i j
    exact hb i j
  have hd : B.det = 1 := by
    have h : (Int.castRingHom ℚ) B.det = 1 := by
      rw [RingHom.map_det, hB, det_mul, det_mul, det_transpose,
        ← RingHom.map_det, hM, hT, map_one, one_mul, one_mul]
    change (B.det : ℚ) = 1 at h
    exact_mod_cast h
  have hu : IsUnit (Bᵀ).det := by rw [det_transpose, hd]; exact isUnit_one
  let u : (n → ℤ) ≃ₗ[ℤ] (n → ℤ) :=
    { toFun := (Bᵀ).mulVec
      invFun := ((Bᵀ)⁻¹).mulVec
      left_inv := fun x => by rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
      right_inv := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
      map_add' := fun x y => mulVec_add _ _ _
      map_smul' := fun a x => by simp only [RingHom.id_apply, mulVec_smul] }
  refine ⟨B, hB, hd, u.trans (dotProductEquiv ℤ n), ?_⟩
  intro x y
  change (Bᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (B *ᵥ y)
  rw [mulVec_transpose, dotProduct_mulVec]

end Q473.CE74

#print axioms Q473.CE74.dual_lattice
