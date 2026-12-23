import s05_dual_lattice

namespace Q473.CE74
open Matrix

theorem polar_integral_realization {n : Type*} [Fintype n] [DecidableEq n]
    (M G : Matrix n n ℤ) (T A : Matrix n n ℚ)
    (hM : M.det = 1) (hT : T.det = 1)
    (adj : (Int.castRingHom ℚ).mapMatrix M * A =
      Tᵀ * (Int.castRingHom ℚ).mapMatrix M)
    (gram : A * T = (Int.castRingHom ℚ).mapMatrix G) :
    (Int.castRingHom ℚ).mapMatrix (M * G) =
      Tᵀ * (Int.castRingHom ℚ).mapMatrix M * T ∧
    (Int.castRingHom ℝ).mapMatrix (M * G) =
      ((algebraMap ℚ ℝ).mapMatrix T)ᵀ * (Int.castRingHom ℝ).mapMatrix M *
        (algebraMap ℚ ℝ).mapMatrix T ∧
    (M * G).det = 1 ∧
    ∃ e : (n → ℤ) ≃ₗ[ℤ] Module.Dual ℤ (n → ℤ),
      ∀ x y, e x y = x ⬝ᵥ ((M * G) *ᵥ y) := by
  have hQ : (Int.castRingHom ℚ).mapMatrix (M * G) =
      Tᵀ * (Int.castRingHom ℚ).mapMatrix M * T := by
    rw [map_mul, ← gram, ← mul_assoc, adj]
  have integral : ∀ i j, ∃ z : ℤ, (z : ℚ) =
      (Tᵀ * (Int.castRingHom ℚ).mapMatrix M * T) i j := by
    intro i j
    exact ⟨(M * G) i j, congrArg (fun B : Matrix n n ℚ => B i j) hQ⟩
  obtain ⟨B, hB, hd, e, he⟩ := dual_lattice M T hM hT integral
  have eq : B = M * G := by
    ext i j
    have h : (B i j : ℚ) = ((M * G) i j : ℚ) :=
      congrArg (fun C : Matrix n n ℚ => C i j) (hB.trans hQ.symm)
    exact_mod_cast h
  subst B
  refine ⟨hQ, ?_, hd, e, he⟩
  have cast (C : Matrix n n ℤ) :
      (algebraMap ℚ ℝ).mapMatrix ((Int.castRingHom ℚ).mapMatrix C) =
        (Int.castRingHom ℝ).mapMatrix C := by
    ext i j
    change (algebraMap ℚ ℝ) (C i j : ℚ) = (C i j : ℝ)
    exact map_intCast (algebraMap ℚ ℝ) (C i j)
  have realEq := congrArg ((algebraMap ℚ ℝ).mapMatrix) hQ
  rw [cast, map_mul _ (Tᵀ * (Int.castRingHom ℚ).mapMatrix M) T,
    map_mul _ Tᵀ ((Int.castRingHom ℚ).mapMatrix M), cast] at realEq
  exact realEq

end Q473.CE74
