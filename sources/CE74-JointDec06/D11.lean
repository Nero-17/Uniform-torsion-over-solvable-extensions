import ExactJoinEnd19Inverse
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace Q473Plus.Lie.Nearby

open Matrix

/-- The sign of the determinant is absorbed into the integral reverse map. -/
theorem d11_reverse {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    ∃ N : Matrix (Fin n) (Fin n) ℤ,
      N * M = (M.det.natAbs : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) ∧
      M * N = (M.det.natAbs : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  by_cases h : 0 ≤ M.det
  · refine ⟨M.adjugate, ?_, ?_⟩ <;>
      rw [Int.natCast_natAbs, abs_of_nonneg h] <;>
      first | exact Matrix.adjugate_mul M | exact Matrix.mul_adjugate M
  · refine ⟨-M.adjugate, ?_, ?_⟩
    · rw [neg_mul, Matrix.adjugate_mul, Int.natCast_natAbs,
        abs_of_neg (lt_of_not_ge h), neg_smul]
    · rw [mul_neg, Matrix.mul_adjugate, Int.natCast_natAbs,
        abs_of_neg (lt_of_not_ge h), neg_smul]

theorem d11_intertwine {n : ℕ} {M N A B : Matrix (Fin n) (Fin n) ℤ}
    {a : ℤ} (ha : a ≠ 0) (left : N * M = a • (1 : Matrix (Fin n) (Fin n) ℤ))
    (right : M * N = a • (1 : Matrix (Fin n) (Fin n) ℤ))
    (h : M * A = B * M) : N * B = A * N := by
  have eq := congrArg (fun T => N * T * N) h
  change N * (M * A) * N = N * (B * M) * N at eq
  rw [← mul_assoc N M A, left, smul_mul_assoc, one_mul, smul_mul_assoc,
    ← mul_assoc N B M, mul_assoc (N * B) M N, right, mul_smul_comm, mul_one] at eq
  ext i j
  apply mul_left_cancel₀ ha
  exact congrArg (fun T : Matrix (Fin n) (Fin n) ℤ => T i j) eq.symm

theorem d11_degree {n g D : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (nz : M.det ≠ 0) (bound : M.det.natAbs ≤ D)
    {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (x : X →+ Y)
    {ι : Type*} (source target : ι → Matrix (Fin n) (Fin n) ℤ)
    (linear : ∀ i, M * source i = target i * M)
    (evaluate : ∀ (N : Matrix (Fin n) (Fin n) ℤ) (a : ℕ),
      (∀ i, N * target i = source i * N) →
      N * M = (a : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) →
      M * N = (a : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) →
      ∃ y : Y →+ X, (∀ z, y (x z) = a • z) ∧ (∀ z, x (y z) = a • z))
    (divisible : ∀ a : ℕ, a ≠ 0 → Function.Surjective (fun z : Y => a • z))
    (torsion : ∀ a : ℕ, a ≠ 0 →
      Finite {z : X // a • z = 0} ∧ Nat.card {z : X // a • z = 0} ≤ a ^ (2*g)) :
    Function.Surjective x ∧ Finite x.ker ∧ Nat.card x.ker ≤ D ^ (2*g) := by
  obtain ⟨N, left, right⟩ := d11_reverse M
  have ha : M.det.natAbs ≠ 0 := by simpa using nz
  have hz : (M.det.natAbs : ℤ) ≠ 0 := by exact_mod_cast ha
  obtain ⟨y, yx, xy⟩ := evaluate N M.det.natAbs
    (fun i => d11_intertwine hz left right (linear i)) left right
  obtain ⟨fin, card⟩ := torsion M.det.natAbs ha
  let _ := fin
  let inclusion : x.ker → {z : X // M.det.natAbs • z = 0} := fun z =>
    ⟨z.val, by
      have hz : x z.val = 0 := z.property
      rw [← yx, hz, map_zero]⟩
  have inj : Function.Injective inclusion := by
    intro u v huv
    have hval := congrArg (fun z : {z : X // M.det.natAbs • z = 0} => z.val) huv
    exact Subtype.ext hval
  refine ⟨?_, Finite.of_injective inclusion inj, ?_⟩
  · intro z
    obtain ⟨w, hw⟩ := divisible M.det.natAbs ha z
    exact ⟨y w, (xy w).trans hw⟩
  · exact (Nat.card_le_card_of_injective inclusion inj).trans
      (card.trans (Nat.pow_le_pow_left bound _))

end Q473Plus.Lie.Nearby
