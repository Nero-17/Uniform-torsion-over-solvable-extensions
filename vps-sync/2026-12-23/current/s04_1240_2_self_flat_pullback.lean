import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

variable {X Y U : Scheme.{u}} (f : X ⟶ Y) (i : U ⟶ Y)

theorem self_flat_pullback_1240 (hf : Flat (pullback.fst f f)) :
    Flat (pullback.fst (pullback.snd f i) (pullback.snd f i)) := by
  let g := pullback.snd f i
  have outer : IsPullback (pullback.snd g g ≫ pullback.fst f i)
      (pullback.fst g g) f (pullback.fst f i ≫ f) := by
    rw [(IsPullback.of_hasPullback f i).w]
    exact (IsPullback.of_hasPullback g g).flip.paste_horiz (IsPullback.of_hasPullback f i)
  have square := outer.of_right' (IsPullback.of_hasPullback f f).flip
  exact MorphismProperty.of_isPullback (P := @Flat) square hf

theorem finite_surjective_self_flat_pullback_1240 [IsFinite f] [Surjective f]
    (hf : Flat (pullback.fst f f)) :
    IsFinite (pullback.snd f i) ∧ Surjective (pullback.snd f i) ∧
      Flat (pullback.fst (pullback.snd f i) (pullback.snd f i)) :=
  ⟨inferInstance, inferInstance, self_flat_pullback_1240 f i hf⟩

end AlgebraicGeometry
