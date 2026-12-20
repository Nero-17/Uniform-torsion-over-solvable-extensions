import AtlasSectionCanonical19
import Q473Plus.Effect.TrivialRefinement
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4200
theorem canonical_cover19 {L I : Type} [Field L] [Fintype I]
    {X : Scheme.{0}} [IsIntegral X] [CompactSpace X]
    (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective I)
    (D : X.Modules) (can : fixedCanonical π D)
    (V : X.Opens) (hv : genericPoint X ∈ V) :
    ∃ (r : ℕ) (U : Fin r → X.Opens) (idx : Fin r → live g) (i : Fin r),
      (∀ j, Nonempty (U j)) ∧ (∀ j, U j ≤ projectiveOpen g (idx j)) ∧
      U i ≤ V ∧ (∀ j, Nonempty (SheafOfModules.over D (U j) ≅ SheafOfModules.unit _)) ∧
      iSup U = ⊤ ∧ ∀ j, genericPoint X ∈ U j := by
  refine canonical_refined_cover19 π g D can ?_ V hv
  intro h x W hx
  obtain ⟨U,hu,⟨f⟩⟩ := h.1 x
  exact ⟨U ⊓ W,⟨hu,hx⟩,inf_le_right,⟨smaller_triv D inf_le_left f⟩⟩
#print axioms canonical_cover19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

