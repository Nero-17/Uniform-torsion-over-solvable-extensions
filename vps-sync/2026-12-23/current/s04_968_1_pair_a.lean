import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.GaussLemma

open Polynomial IsLocalization
open scoped nonZeroDivisors

namespace Q473.Strata968

theorem genericEquation (K E : Type*) [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E] :
    ∃ p : K[X], p.Monic ∧ Irreducible p ∧ Nonempty (AdjoinRoot p ≃ₐ[K] E) := by
  let b := Field.powerBasisOfFiniteOfSeparable K E
  have hi := Algebra.IsSeparable.isIntegral K b.gen
  exact ⟨minpoly K b.gen, minpoly.monic hi, minpoly.irreducible hi,
    ⟨AdjoinRoot.equiv' (minpoly K b.gen) b
      (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) (minpoly.aeval _ _)⟩⟩

theorem clearGenericEquation (R K E : Type*) [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field E] [Algebra K E] [FiniteDimensional K E] [Algebra.IsSeparable K E] :
    ∃ q : R[X], q.IsPrimitive ∧ Irreducible q ∧
      ∃ p : K[X], p.Monic ∧ Irreducible p ∧
        Associated (q.map (algebraMap R K)) p ∧ Nonempty (AdjoinRoot p ≃ₐ[K] E) := by
  obtain ⟨p, hm, hi, he⟩ := genericEquation K E
  let f := integerNormalization R⁰ p
  obtain ⟨c, hc, h⟩ := integerNormalization_spec R⁰ p
  rw [Algebra.smul_def, algebraMap_apply] at h
  have inj := IsFractionRing.injective R K
  have hu : IsUnit (C (algebraMap R K c) : K[X]) :=
    (isUnit_iff_ne_zero.mpr (mt ((injective_iff_map_eq_zero (algebraMap R K)).mp inj c) (nonZeroDivisors.ne_zero hc))).map C
  have hf : f.map (algebraMap R K) ≠ 0 := by
    rw [show f.map (algebraMap R K) = _ from h]
    exact mul_ne_zero hu.ne_zero hi.ne_zero
  have hf0 : f ≠ 0 := fun h0 => hf (by rw [h0, Polynomial.map_zero])
  have hct : f.content ≠ 0 := by simpa only [Ne, content_eq_zero_iff] using hf0
  have hv : IsUnit (C (algebraMap R K f.content) : K[X]) :=
    (isUnit_iff_ne_zero.mpr (mt ((injective_iff_map_eq_zero (algebraMap R K)).mp inj _) hct)).map C
  have hmul : C (algebraMap R K f.content) * f.primPart.map (algebraMap R K) =
      C (algebraMap R K c) * p := by
    rw [← Polynomial.map_C, ← Polynomial.map_mul, ← f.eq_C_content_mul_primPart]
    exact h
  have ha : Associated (f.primPart.map (algebraMap R K)) p := by
    have helper (a u : K[X]) (hunit : IsUnit u) : Associated a (u * a) := by
      obtain ⟨v, rfl⟩ := hunit
      exact ⟨v, mul_comm _ _⟩
    exact (helper _ _ hv).trans ((Associated.of_eq hmul).trans (helper _ _ hu).symm)
  exact ⟨f.primPart, f.isPrimitive_primPart,
    f.isPrimitive_primPart.irreducible_of_irreducible_map_of_injective inj
      (ha.irreducible_iff.mpr hi), p, hm, hi, ha, he⟩

end Q473.Strata968
