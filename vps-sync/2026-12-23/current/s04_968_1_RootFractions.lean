import Mathlib

open Polynomial IsLocalization
open scoped nonZeroDivisors

namespace Q473.Strata968

set_option backward.isDefEq.respectTransparency false in
theorem rootFractions {R K E : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field E] [Algebra K E]
    (q : R[X]) (p : K[X]) (ha : Associated (q.map (algebraMap R K)) p)
    (e : AdjoinRoot p ≃ₐ[K] E) :
    let j := e.toAlgHom.toRingHom.comp (AdjoinRoot.map (algebraMap R K) q p ha.symm.dvd)
    ∀ z : E, ∃ (g : R[X]) (d : R), d ≠ 0 ∧
      j (AdjoinRoot.mk q g) = algebraMap K E (algebraMap R K d) * z ∧
      j (AdjoinRoot.mk q (C d)) ≠ 0 ∧
      j (AdjoinRoot.mk q (C d)) = algebraMap K E (algebraMap R K d) := by
  intro j z
  let f := AdjoinRoot.map (algebraMap R K) q p ha.symm.dvd
  have he : f.comp (AdjoinRoot.mk q) =
      (AdjoinRoot.mk p).comp (Polynomial.mapRingHom (algebraMap R K)) := by
    ext <;> simp [f, AdjoinRoot.mk_C]
  have eval (g : R[X]) : j (AdjoinRoot.mk q g) =
      e (AdjoinRoot.mk p (g.map (algebraMap R K))) :=
    congrArg e (DFunLike.congr_fun he g)
  obtain ⟨u, hu⟩ := (show Function.Surjective (AdjoinRoot.mk p) from
    AdjoinRoot.mk_surjective) (e.symm z)
  obtain ⟨d, hd, h⟩ := integerNormalization_spec R⁰ u
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at h
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hdK : algebraMap R K d ≠ 0 :=
    fun hzero => hd0 (IsFractionRing.injective R K (hzero.trans (map_zero _).symm))
  have const : e (AdjoinRoot.mk p (C (algebraMap R K d))) =
      algebraMap K E (algebraMap R K d) := e.commutes _
  have den : j (AdjoinRoot.mk q (C d)) = algebraMap K E (algebraMap R K d) := by
    rw [eval, Polynomial.map_C, const]
  refine ⟨integerNormalization R⁰ u, d, hd0, ?_, ?_, den⟩
  · rw [eval, h, map_mul, map_mul, const, hu, e.apply_symm_apply]
  · rw [den]
    exact fun hzero => hdK ((algebraMap K E).injective (hzero.trans (map_zero _).symm))

#print axioms rootFractions
end Q473.Strata968
