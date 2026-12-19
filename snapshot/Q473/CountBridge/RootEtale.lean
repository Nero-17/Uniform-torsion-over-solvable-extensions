import Q473.CountBridge.CoefficientOpen
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite

open AlgebraicGeometry Polynomial

namespace Q473.CountBridge

universe u

/-- The Bézout relation for a monic separable polynomial gives a standard
étale presentation with localization parameter one. -/
theorem adjoinRoot_standardEtale {R : Type u} [CommRing R] (p : Polynomial R)
    (hm : p.Monic) (hs : p.Separable) : Algebra.IsStandardEtale R (AdjoinRoot p) := by
  obtain ⟨a, b, hab⟩ := hs
  let P : StandardEtalePair R := ⟨p, hm, 1, b, a, 0, by
    rw [pow_zero, mul_comm _ b, mul_comm _ a, add_comm]
    exact hab⟩
  have hu : IsUnit (AdjoinRoot.mk P.f P.g) := by
    change IsUnit (AdjoinRoot.mk p 1)
    rw [map_one]
    exact isUnit_one
  let e := IsLocalization.atUnit (AdjoinRoot P.f) (Localization.Away (AdjoinRoot.mk P.f P.g))
    (AdjoinRoot.mk P.f P.g) hu
  exact Algebra.IsStandardEtale.of_equiv
    (P.equivAwayAdjoinRoot.trans (e.symm.restrictScalars R))

theorem rootRing_etale (k : Type u) [Field k] (n : ℕ) :
    Algebra.Etale (ParameterRing k n) (RootRing k n) := by
  letI := adjoinRoot_standardEtale _ (openMonic_monic k n) (openMonic_separable k n)
  infer_instance

theorem rootCover_finite (k : Type u) [Field k] (n : ℕ) :
    IsFinite (Spec.algebraMap (ParameterRing k n) (RootRing k n)) := by
  unfold Spec.algebraMap
  rw [IsFinite.SpecMap_iff]
  change RingHom.Finite (algebraMap (ParameterRing k n) (RootRing k n))
  rw [RingHom.finite_algebraMap]
  exact rootRing_finite k n

theorem rootCover_etale (k : Type u) [Field k] (n : ℕ) :
    Etale (Spec.algebraMap (ParameterRing k n) (RootRing k n)) := by
  unfold Spec.algebraMap
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  change RingHom.Etale (algebraMap (ParameterRing k n) (RootRing k n))
  rw [RingHom.etale_algebraMap]
  exact rootRing_etale k n

/-- The specialization at `X^n - 1` exhibits a point of the separable locus. -/
theorem separabilityParameter_ne_zero (k : Type u) [Field k] [CharZero k]
    {n : ℕ} (hn : 0 < n) : separabilityParameter k n ≠ 0 := by
  have hs : (X ^ n - C (1 : k)).Separable :=
    separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr hn.ne') one_ne_zero
  have hu := (separable_coeff_iff (monic_X_pow_sub_C (1 : k) hn.ne')
    (natDegree_X_pow_sub_C _)).mp hs
  intro h
  exact hu (by rw [h, map_zero])

theorem parameterRing_isDomain (k : Type u) [Field k] [CharZero k] {n : ℕ} (hn : 0 < n) :
    IsDomain (ParameterRing k n) :=
  IsLocalization.Away.isDomain (S := ParameterRing k n) (separabilityParameter_ne_zero k hn)

theorem rootRing_rank (k : Type u) [Field k] [CharZero k] {n : ℕ} (hn : 0 < n) :
    Module.finrank (ParameterRing k n) (RootRing k n) = n := by
  letI := parameterRing_isDomain k hn
  refine (AdjoinRoot.powerBasis' (openMonic_monic k n)).finrank.trans ?_
  change (openMonic k n).natDegree = n
  unfold openMonic
  rw [(universalMonic_monic k n).natDegree_map, universalMonic_natDegree]

end Q473.CountBridge
