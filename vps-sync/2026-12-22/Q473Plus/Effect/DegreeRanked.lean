import Q473Plus.Effect.DegreeFamily
import Q473Plus.Effect.RankedTower
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

namespace Q473Plus.Effect.Degree
open AlgebraicGeometry Payload.GeometricFamily

private theorem polynomial_space_bound (K I : Type) [Field K] [Finite I] :
    topologicalKrullDim (Spec (CommRingCat.of (MvPolynomial I K))) < ↑(Nat.card I + 1) := by
  change topologicalKrullDim (PrimeSpectrum (MvPolynomial I K)) < _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.cast_lt]
  exact Nat.lt_succ_self _

noncomputable def coefficientRanked {K J : Type} [Field K] [Finite J]
    (E : Set (MvPolynomial J K)) (d : ℕ) : Ranked K where
  family := coefficientFamily E d
  r := Nat.card (Fin d ⊕ J × Fin d) + 1
  d := d + 1
  base_dim := by
    refine lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) ?_
    have h := polynomial_space_bound K (Fin d)
    rw [Nat.card_fin] at h
    exact h
  fibre_dim := by
    intro b _
    refine lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) ?_
    exact lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _)
      (polynomial_space_bound K (Fin d ⊕ J × Fin d))

end Q473Plus.Effect.Degree
