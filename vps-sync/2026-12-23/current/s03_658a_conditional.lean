import Mathlib

namespace Q473Plus.Bracket658
open Matrix
variable {R : Type*} [CommRing R]
local notation "M" => Matrix (Fin 2) (Fin 2) R

private theorem diag658 (A : M) (h : A.trace = 0) : A 1 1 = - A 0 0 := by
  have e : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using h
  linear_combination e

theorem mixed (A B : M) (hA : A.trace = 0) (hB : B.trace = 0)
    (p a b w : R) (L : ℕ) (hb : p ∣ b) :
    ∃ t : R, b = p * t ∧
      (a + b*w) • (A * (p^L • B)) - (a - b*w) • ((p^L • B) * A) =
        p^L • (a • (A * B - B * A) + (p*t*w*(A * B).trace) • (1 : M)) ∧
      (a + b*w) • (A * ((p^L*p*w) • (1 : M))) -
        (a - b*w) • (((p^L*p*w) • (1 : M)) * A) =
        p^L • ((p*(2*b*w^2)) • A) := by
  obtain ⟨t, rfl⟩ := hb
  refine ⟨t, rfl, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      diag658 A hA, diag658 B hB] <;> ring

theorem twice {V : Type*} (σ : V → V) (h : Function.Involutive σ)
    (T U U' : V → V) (hu : ∀ x, σ (U x) = U' (σ x)) (x : V) :
    T (σ (U (σ x))) = T (U' x) := by rw [hu, h x]

theorem selfBracket (A B : M) (hA : A.trace = 0) (hB : B.trace = 0)
    (p c d w : R) (L m : ℕ) (hm : m = 2 * L) :
    ∃ C : M, C.trace = 0 ∧
      (p^L • (A + (p*c*w) • (1 : M))) * (p^L • (B - (p*d*w) • (1 : M))) -
      (p^L • (B + (p*d*w) • (1 : M))) * (p^L • (A - (p*c*w) • (1 : M))) =
      p^m • C := by
  refine ⟨A * B - B * A + (2*p*c*w) • B - (2*p*d*w) • A, ?_, ?_⟩
  · simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, diag658 A hA, diag658 B hB] <;> ring
  · rw [hm, two_mul, pow_add]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

end Q473Plus.Bracket658
