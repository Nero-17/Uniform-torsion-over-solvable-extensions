import Q473.CountBridge.Problems
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Topology.KrullDimension

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Q473.CountBridge

universe u

/-- Two points over the same field point lift to the self-pullback.
For a monomorphism its projections coincide. -/
theorem subsingleton_of_mono_to_field {L : Type u} [Field L] {X : Scheme.{u}}
    (x : X ⟶ ptSpec L) [Mono x] : Subsingleton X := by
  constructor
  intro a b
  have hab : x a = x b := (specOrderIsoPrimeSpectrum (CommRingCat.of L)).injective
    (Subsingleton.elim (α := PrimeSpectrum L) _ _)
  obtain ⟨z, ha, hb⟩ := Scheme.Pullback.exists_preimage_pullback a b hab
  have he : pullback.fst x x = pullback.snd x x :=
    (cancel_mono x).mp pullback.condition
  rw [he] at ha
  exact ha.symm.trans hb

/-- This bound also applies when the source is empty. -/
theorem not_positive_of_mono_to_field {L : Type u} [Field L] {X : Scheme.{u}}
    (x : X ⟶ ptSpec L) [Mono x] : ¬ 0 < topologicalKrullDim X := by
  have := subsingleton_of_mono_to_field x
  have hdisc : DiscreteTopology X := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro a
    have ha : ({a} : Set X) = Set.univ :=
      Set.eq_univ_of_forall (fun b => Subsingleton.elim b a)
    rw [ha]
    exact isOpen_univ
  exact not_lt_of_ge (topologicalKrullDim_zero_of_discreteTopology X)

end Q473.CountBridge
