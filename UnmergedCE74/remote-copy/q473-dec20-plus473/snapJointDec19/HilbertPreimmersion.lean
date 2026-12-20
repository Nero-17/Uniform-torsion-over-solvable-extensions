import HilbertClosedRecovery
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

namespace Q473Plus.Effect.Payload.HilbertParameterCode
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem preimmersionFibreIso {L : Type} [Field L] {X Z : Scheme.{0}}
    (f : X ⟶ Z) [IsPreimmersion f] (z : Spec (.of L) ⟶ Z)
    (h : Nonempty ↥(pullback f z)) : IsIso (pullback.snd f z) := by
  obtain ⟨x⟩ := h
  haveI : Surjective (pullback.snd f z) := ⟨fun y => ⟨x, Subsingleton.elim _ y⟩⟩
  haveI : IsClosedImmersion (pullback.snd f z) :=
    IsClosedImmersion.of_isPreimmersion _ (by
      rw [AlgebraicGeometry.range_eq_univ]
      exact isClosed_univ)
  exact isIso_of_isClosedImmersion_of_surjective (pullback.snd f z)

end Q473Plus.Effect.Payload.HilbertParameterCode
