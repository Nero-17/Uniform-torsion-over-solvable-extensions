import HilbertChartRecovery
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

namespace Q473Plus.Effect.Payload.HilbertParameterCode
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 4000000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X : Scheme.{0}} {U : X.OpenCover.{0}} {p : X ⟶ Spec (.of K)}
    {m : ℕ} (w : HilbertParameterCode U p L m)

theorem closedFibreIso {Z : Scheme.{0}} (f : X ⟶ Z) [IsClosedImmersion f]
    (z : Spec (.of L) ⟶ Z) (h : Nonempty ↥(pullback f z)) :
    IsIso (pullback.snd f z) := by
  obtain ⟨x⟩ := h
  haveI : Surjective (pullback.snd f z) := ⟨fun y => ⟨x, Subsingleton.elim _ y⟩⟩
  exact isIso_of_isClosedImmersion_of_surjective (pullback.snd f z)

theorem closedRecovery {test : (Fin m → L) → Prop}
    [IsClosedImmersion (prod.lift p w.g)]
    (defined : ∀ x, test x → (w.decode x).isSome = true)
    (nonempty : ∀ x, test x → ∀ t, w.decode x = some t →
      Nonempty ↥(pullback (prod.lift p w.g)
        (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K L))) t))) :
    ∀ x, test x → ∃ a : hilbertChartPoints U p L,
      w.decode x = some (a.2.val ≫ U.f a.1 ≫ w.g) := by
  apply w.chartRecovery defined
  intro x hx t ht
  exact closedFibreIso (prod.lift p w.g)
    (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K L))) t) (nonempty x hx t ht)

end Q473Plus.Effect.Payload.HilbertParameterCode
