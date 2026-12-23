import Mathlib

namespace Q473.DescMod3
open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem three (A : Matrix I I ℤ)
    (h : ∀ x : I → ZMod 3, (A.map fun a => (a : ZMod 3)) *ᵥ x = x) :
    ∃ B : Matrix I I ℤ, A = 1 + (3 : ℕ) • B := by
  have hd (i j : I) : (3 : ℤ) ∣ A i j - (1 : Matrix I I ℤ) i j := by
    have hj := h (Pi.single j 1)
    rw [Matrix.mulVec_single_one] at hj
    have hij : (A i j : ZMod 3) = (Pi.single j 1 : I → ZMod 3) i :=
      congrFun hj i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    rw [Int.cast_sub, hij]
    by_cases e : i = j
    · subst i
      simp
    · simp [Matrix.one_apply, e, Pi.single_eq_of_ne e]
  choose b hb using hd
  refine ⟨Matrix.of b, ?_⟩
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, nsmul_eq_mul]
  norm_num
  linarith [hb i j]

#print axioms three
end Q473.DescMod3
