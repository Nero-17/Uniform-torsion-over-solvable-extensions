import Mathlib
namespace Q473Plus.Lie.Grid.Model
open scoped NNReal
noncomputable section
variable (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra ℚ_[p] F]
  [Algebra.IsAlgebraic ℚ_[p] F]

def padicSpectralValuation : Valuation F ℝ≥0 where
  toFun x := ⟨spectralNorm ℚ_[p] F x,spectralNorm_nonneg x⟩
  map_zero' := NNReal.eq spectralNorm_zero
  map_one' := NNReal.eq spectralNorm_one
  map_mul' x y := NNReal.eq (map_mul (spectralMulAlgNorm ℚ_[p] F) x y)
  map_add_le_max' x y := isNonarchimedean_spectralNorm x y

abbrev spectralIntegers := (padicSpectralValuation p F).integer

theorem spectral_mem (x : F) :
    x ∈ spectralIntegers p F ↔ spectralNorm ℚ_[p] F x ≤ 1 := Iff.rfl

theorem spectral_prime_lt : padicSpectralValuation p F (p : F) < 1 := by
  change spectralNorm ℚ_[p] F (p : F) < 1
  rw [← map_natCast (algebraMap ℚ_[p] F),spectralNorm_extends]
  exact Padic.norm_p_lt_one

theorem spectral_prime_ne : (p : spectralIntegers p F) ≠ 0 := by
  let _ : CharZero F := charZero_of_injective_algebraMap
    (algebraMap ℚ_[p] F).injective
  exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

theorem spectral_prime_nonunit : ¬ IsUnit (p : spectralIntegers p F) := by
  intro h
  obtain ⟨b,hb⟩ := isUnit_iff_dvd_one.mp h
  have he := congrArg (fun a : spectralIntegers p F => (a : F)) hb
  change ((1 : spectralIntegers p F) : F) = (((p : spectralIntegers p F)*b : spectralIntegers p F) : F) at he
  push_cast at he
  let v := padicSpectralValuation p F
  have hv : v b.val ≤ 1 := b.property
  have hm := congrArg v he
  rw [map_one,map_mul] at hm
  exact (not_lt.mpr hm.le) ((mul_le_of_le_one_right' hv).trans_lt (spectral_prime_lt p F))

example : ValuationRing (spectralIntegers p F) := inferInstance
example : IsFractionRing (spectralIntegers p F) F := inferInstance
end
end Q473Plus.Lie.Grid.Model

