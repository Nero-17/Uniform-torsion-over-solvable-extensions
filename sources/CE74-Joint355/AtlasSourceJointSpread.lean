import AtlasSourceGenericCompactification
import AtlasSourceJointSmooth
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 4000000
theorem sourceJointSpread {M D B : Scheme.{0}} [IsIntegral B]
    (q : M ⟶ B) [IsProper q] [LocallyOfFinitePresentation q]
    {K : Type} [Field K] [CharZero K] (t : B ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType t] [Smooth (q ≫ t)] (d : D ⟶ B) [Smooth d] [IsDominant d]
    (gi : GeometricallyIntegral (pullback.snd q (B.fromSpecStalk (genericPoint B))))
    (spread : ∀ {Y : Scheme.{0}} (f : Y ⟶ B) [LocallyOfFiniteType f] [QuasiCompact f],
      GeometricallyIntegral (pullback.snd f (B.fromSpecStalk (genericPoint B))) →
      ∃ W : B.Opens, genericPoint B ∈ W ∧ ∀ {E : Type} [Field E]
        (b : Spec (CommRingCat.of E) ⟶ B), b (IsLocalRing.closedPoint E) ∈ W →
          IsIntegral (pullback f b)) :
    ∃ V : B.Opens, Nonempty V ∧ Surjective (pullback.snd d V.ι) ∧
      Smooth (pullback.snd q V.ι) ∧ GeometricallyIntegral (pullback.snd q V.ι) := by
  obtain ⟨U,hU,sm⟩ := smooth_projective_shrink q t
  obtain ⟨W,hW,ok⟩ := spread q gi
  let R : B.Opens := U ⊓ W
  have : Nonempty R := ⟨⟨genericPoint B,hU,hW⟩⟩
  obtain ⟨V,le,ne,sur⟩ := sourceShrinkInside d R
  change V ≤ U ⊓ W at le
  refine ⟨V,ne,sur,sourcePullSmooth q (le.trans inf_le_left),?_⟩
  constructor
  intro E _ b Z a c sq
  have int := ok (b ≫ V.ι) ((le.trans inf_le_right) (b (IsLocalRing.closedPoint E)).property)
  have outer := sq.paste_horiz (IsPullback.of_hasPullback q V.ι)
  exact IsIntegral.of_isIso outer.isoPullback.inv
#print axioms sourceJointSpread
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
