import Q473StrataOpenO
import AtlasSourceGenericPoint
import AtlasSourceJointSpread

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option maxHeartbeats 5500000

theorem genericSmoothIntegralIntersection {U X B : Scheme.{0}} [IsIntegral X] [IsIntegral B]
    (i : U ⟶ X) [IsDominant i] [QuasiCompact i]
    (f : X ⟶ B) [LocallyOfFinitePresentation f] [GeometricallyIntegral (i ≫ f)]
    (generic : ∀ W : Set B, IsOpen W → W.Nonempty → genericPoint B ∈ W)
    (aboveBase : ∀ x : X, f x = genericPoint B → x ∈ f.smoothLocus)
    (pieces : ∃ p : Finset (Set B × Set B),
      (∀ j ∈ p, IsOpen j.1 ∧ IsClosed j.2) ∧
        f '' (f.smoothLocus : Set X)ᶜ = ⋃ j ∈ p, j.1 ∩ j.2)
    (spread : GeometricallyIntegral (pullback.snd f (B.fromSpecStalk (genericPoint B))) →
      ∃ W : B.Opens, genericPoint B ∈ W ∧ ∀ {E : Type} [Field E]
        (b : Spec (CommRingCat.of E) ⟶ B), b (IsLocalRing.closedPoint E) ∈ W →
          IsIntegral (pullback f b)) :
    ∃ V : B.Opens, genericPoint B ∈ V ∧ f ⁻¹' (V : Set B) ⊆ f.smoothLocus ∧
      GeometricallyIntegral (pullback.snd f V.ι) ∧
      ∀ (E : Type) [Field E] (x : Spec (CommRingCat.of E) ⟶ V),
        IsIntegral (pullback x (pullback.snd f V.ι)) := by
  obtain ⟨W,hw,ok⟩ := spread (ChildTags.sourceGenericPoint i f)
  obtain ⟨A,oa,ha,sub,_⟩ := largestSmoothBaseOpen21 f (genericPoint B) generic aboveBase pieces
  let V : B.Opens := (⟨A,oa⟩ : B.Opens) ⊓ W
  have gi : GeometricallyIntegral (pullback.snd f V.ι) := by
    constructor
    intro E _ b Z a c sq
    have int := ok (b ≫ V.ι) (b (IsLocalRing.closedPoint E)).property.2
    have outer := sq.paste_horiz (IsPullback.of_hasPullback f V.ι)
    exact IsIntegral.of_isIso outer.isoPullback.inv
  refine ⟨V,⟨ha,hw⟩,fun _ hx => sub hx.1,gi,?_⟩
  intro E fld x
  letI := gi
  exact GeometricallyIntegral.isIntegral_of_subsingleton
    (f := pullback.fst x (pullback.snd f V.ι))

#print axioms genericSmoothIntegralIntersection
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

