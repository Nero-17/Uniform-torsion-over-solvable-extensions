import Linear07
import RelativeCover07

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload

namespace Cartier473

variable {I : Type} (S : Scheme.{0}) [IsAffine S]

theorem affine_snd09 :
    IsAffineHom (prod.snd : S ⨯ projective I ⟶ projective I) := by
  have h := IsPullback.of_hasBinaryProduct' S (projective I)
  first
  | exact MorphismProperty.of_isPullback h (inferInstance : IsAffineHom (terminal.from S))
  | exact MorphismProperty.of_isPullback h.flip (inferInstance : IsAffineHom (terminal.from S))

noncomputable def standard_open09 (j : I) : (S ⨯ projective I).affineOpens := by
  letI := affine_snd09 (I := I) S
  exact ⟨_, (coord_affine j).preimage (prod.snd : S ⨯ projective I ⟶ projective I)⟩

theorem standard_cover09 (x : ↥(S ⨯ projective I)) :
    ∃ j : I, x ∈ (standard_open09 S j).1 :=
  linear07_cover x

theorem projective_fibre_cover09 {E P : Scheme.{0}} (i : E ⟶ P)
    [IsClosedImmersion i] (f : S ⨯ projective I ⟶ P) :
    (∀ x : pullback i f, ∃ j : I,
      x ∈ (cover06 (pullback.snd i f) (standard_open09 S j)).1) ∧
    (∀ j : I, Function.Surjective
      ((pullback.snd i f).app (standard_open09 S j).1).hom) :=
  relative_cover07 i f (standard_open09 S) (standard_cover09 S)

end Cartier473
