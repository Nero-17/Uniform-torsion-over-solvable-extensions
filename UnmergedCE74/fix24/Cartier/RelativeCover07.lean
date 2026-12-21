import Cover06
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cartier473

theorem relative_cover07 {E P B : Scheme.{0}} (i : E ⟶ P)
    [IsClosedImmersion i] (f : B ⟶ P) {ι : Type*} (A : ι → B.affineOpens)
    (cover : ∀ y : B, ∃ j, y ∈ (A j).1) :
    (∀ x : ↥(pullback i f : Scheme.{0}), ∃ j, x ∈ (cover06 (pullback.snd i f) (A j)).1) ∧
    (∀ j, Function.Surjective ((pullback.snd i f).app (A j).1).hom) :=
  ⟨cover06_covers (pullback.snd i f) A cover,
    fun j => cover06_surjective (pullback.snd i f) (A j)⟩

end Cartier473

