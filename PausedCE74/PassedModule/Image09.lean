import Image06

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Cartier473

variable {D X P T : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P) (b : T ⟶ P)
  [IsClosedImmersion d] [IsClosedImmersion i]

/-- Base change the ambient embedding first and then the divisor along
the projection to the original group. -/
theorem image09_closed :
    IsClosedImmersion (pullback.snd i b) ∧
    IsClosedImmersion (pullback.snd d (pullback.fst i b)) :=
  ⟨inferInstance, inferInstance⟩

theorem image09_composite_ker :
    (pullback.snd d (pullback.fst i b) ≫ pullback.snd i b).ker.comap
      (pullback.snd i b) = (pullback.snd d (pullback.fst i b)).ker :=
  closed_composite_ker_pull (pullback.snd d (pullback.fst i b)) (pullback.snd i b)

theorem image09_fibre_chart (V : T.affineOpens) (U : (pullback i b).affineOpens)
    (hu : U.1 ≤ (pullback.snd i b) ⁻¹ᵁ V.1) :
    (pullback.snd d (pullback.fst i b)).ker.ideal U =
      Ideal.map ((pullback.snd i b).appLE V.1 U.1 hu).hom
        ((pullback.snd d (pullback.fst i b) ≫ pullback.snd i b).ker.ideal V) :=
  closedImage06 (pullback.snd d (pullback.fst i b)) (pullback.snd i b) V U hu

end Cartier473
