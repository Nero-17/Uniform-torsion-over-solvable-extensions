import Mathlib

/-! Rational trace pairing in an integral Betti basis, and comparison
with an orthonormal basis for the real polarization metric. -/

namespace Q473.PolarBridge

open Matrix

variable {S A : Type*} [Ring S] [Ring A] {N : ℕ}

section Rational

variable [StarRing A] [Algebra ℚ A]

private noncomputable def bettiRow (rat : A →+* Matrix (Fin N) (Fin N) ℚ) (x : A) :
    A →+ ℚ where
  toFun y := trace (rat (star x * y))
  map_zero' := by simp
  map_add' y z := by rw [mul_add, map_add, trace_add]

/-- The trace is taken on the given rational representation, without
normalizing by the dimension of homology. -/
noncomputable def bettiPair (rat : A →+* Matrix (Fin N) (Fin N) ℚ) :
    A →ₗ[ℚ] A →ₗ[ℚ] ℚ :=
  AddMonoidHom.toRatLinearMap
    { toFun := fun x => (bettiRow rat x).toRatLinearMap
      map_zero' := by
        apply LinearMap.ext
        intro y
        change trace (rat (star (0 : A) * y)) = 0
        simp
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro z
        change trace (rat (star (x + y) * z)) =
          trace (rat (star x * z)) + trace (rat (star y * z))
        rw [star_add, add_mul, map_add, trace_add] }

theorem bettiPair_apply (rat : A →+* Matrix (Fin N) (Fin N) ℚ) (x y : A) :
    bettiPair rat x y = trace (rat (star x * y)) := rfl

/-- It suffices that the diagonal entries in the integral basis be integers. -/
theorem bettiPair_integral_of_diagonal [StarRing S] (f : S →+* A)
    (hf : ∀ x, f (star x) = star (f x)) (rat : A →+* Matrix (Fin N) (Fin N) ℚ)
    (hint : ∀ x i, ∃ n : ℤ, rat (f x) i i = (n : ℚ))
    (x y : S) : ∃ z : ℤ, bettiPair rat (f x) (f y) = (z : ℚ) := by
  choose n hn using hint (star x * y)
  refine ⟨∑ i, n i, ?_⟩
  rw [bettiPair_apply, ← hf, ← map_mul, Int.cast_sum]
  exact Finset.sum_congr rfl (fun i _ => hn i)

theorem bettiPair_integral [StarRing S] (f : S →+* A)
    (hf : ∀ x, f (star x) = star (f x)) (rat : A →+* Matrix (Fin N) (Fin N) ℚ)
    (hint : ∀ x i j, ∃ n : ℤ, rat (f x) i j = (n : ℚ)) :
    ∀ x y : S, ∃ z : ℤ, bettiPair rat (f x) (f y) = (z : ℚ) :=
  bettiPair_integral_of_diagonal f hf rat (fun x i => hint x i i)

end Rational

/-- Changing basis after scalar extension preserves faithfulness.
Only the indicated one-sided inverse is used. -/
theorem bettiReal_injective (rat : A →+* Matrix (Fin N) (Fin N) ℚ)
    (ρ : A →+* Matrix (Fin N) (Fin N) ℝ) (B C : Matrix (Fin N) (Fin N) ℝ)
    (hCB : C * B = 1)
    (hconj : ∀ x, ρ x = B * (rat x).map (fun q : ℚ => (q : ℝ)) * C)
    (hrat : Function.Injective rat) : Function.Injective ρ := by
  have undo (x : A) : C * ρ x * B = (rat x).map (fun q : ℚ => (q : ℝ)) := by
    rw [hconj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hCB, Matrix.one_mul,
      Matrix.mul_assoc, hCB, Matrix.mul_one]
  intro x y h
  have he := (undo x).symm.trans ((congrArg (fun M => C * M * B) h).trans (undo y))
  apply hrat
  apply Matrix.ext
  intro i j
  have hij : (rat x i j : ℝ) = (rat y i j : ℝ) := congrArg (fun M => M i j) he
  exact_mod_cast hij

theorem bettiPair_realizes [StarRing A] [Algebra ℚ A]
    (rat : A →+* Matrix (Fin N) (Fin N) ℚ) (ρ : A →+* Matrix (Fin N) (Fin N) ℝ)
    (hρ : ∀ v, ρ (star v) = (ρ v)ᵀ) (B C : Matrix (Fin N) (Fin N) ℝ)
    (hCB : C * B = 1)
    (hconj : ∀ x, ρ x = B * (rat x).map (fun q : ℚ => (q : ℝ)) * C)
    (x y : A) : (bettiPair rat x y : ℝ) = trace ((ρ x)ᵀ * ρ y) := by
  rw [bettiPair_apply, ← hρ x, ← map_mul, hconj, trace_mul_cycle, hCB, Matrix.one_mul]
  exact AddMonoidHom.map_trace (Rat.castHom ℝ) (rat (star x * y))

end Q473.PolarBridge
