import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Finiteness.Basic

open scoped nonZeroDivisors
namespace Q473.CountBridge

/-- A finite algebra of rational functions is regular on a single
principal open. The map to the function field is preserved. -/
theorem finite_common_denominator {A R B K : Type*} [CommRing A] [CommRing R]
    [CommRing B] [Field K] [IsDomain R] [Algebra A B] [Module.Finite A B]
    [Algebra A R] [Algebra A K] [Algebra R K] [IsFractionRing R K]
    [IsScalarTower A R K] (f : B →ₐ[A] K) :
    ∃ u : R⁰,
      let D := Localization.subalgebra K (Submonoid.powers u.val)
        (powers_le_nonZeroDivisors_of_noZeroDivisors
          (nonZeroDivisors.ne_zero u.property))
      ∀ b : B, f b ∈ D := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := B)
  obtain ⟨u, hu⟩ := IsLocalization.exist_integer_multiples_of_finset R⁰ (s.image f)
  refine ⟨u, ?_⟩
  intro D b
  have h : b ∈ Submodule.span A (↑s : Set B) := by rw [hs]; exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨c, hc⟩ := hu (f a) (Finset.mem_image_of_mem f ha)
    refine ⟨c, u.val, Submonoid.mem_powers _, IsLocalization.eq_mk'_iff_mul_eq.mpr ?_⟩
    rw [hc, Algebra.smul_def, mul_comm]
  | zero => rw [map_zero]; exact D.zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact D.add_mem ha hb
  | smul c a _ ha =>
    rw [map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply A R K]
    exact D.mul_mem (D.algebraMap_mem _) ha

end Q473.CountBridge
