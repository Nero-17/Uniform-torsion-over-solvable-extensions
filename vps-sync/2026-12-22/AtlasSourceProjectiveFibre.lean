import AtlasSourceSegreBase
import AtlasSourceRestrictedGeneralType
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 5500
theorem sourceProjectiveFibre {K E : Type} [Field K] [Field E]
    (A F H : GeometricFamily K) (gt : A.FibreAt E)
    (u : F.X ⟶ A.X) (v : F.B ⟶ A.B) [IsOpenImmersion u] [IsOpenImmersion v]
    (eq : u ≫ A.π = F.π ≫ v)
    (i : F.X ⟶ H.X) (j : F.B ⟶ H.B) [IsOpenImmersion i] [IsIso j]
    (ei : i ≫ H.π = F.π ≫ j)
    [Surjective F.π] [GeometricallyIntegral H.π] [Smooth H.π] [IsProper H.π]
    {I : Type} [Fintype I] (g : H.X ⟶ projective I)
    [IsClosedImmersion (prod.lift H.π g)]
    (b : Spec (CommRingCat.of E) ⟶ H.B)
    (n : ℕ) (hn : 0 < n) (dim : topologicalKrullDim ↥(pullback H.π b) = n) :
    letI : IsIntegral (pullback H.π b) :=
      GeometricallyIntegral.geometrically_isIntegral (f := H.π) _ _ _ (.of_hasPullback _ _)
    ∃ D, fixedCanonical (pullback.snd H.π b) D ∧
      ratioDimension (pullback.snd H.π b) D = n := by
  have integ : IsIntegral (pullback H.π b) :=
    GeometricallyIntegral.geometrically_isIntegral (f := H.π) _ _ _ (.of_hasPullback _ _)
  have e : u ≫ A.π = (F.π ≫ j) ≫ (inv j ≫ v) := by simp [eq]
  have hi : IsImmersion (pullback.lift u (F.π ≫ j) e) := by
    have : IsImmersion (pullback.lift u (F.π ≫ j) e ≫ pullback.fst A.π (inv j ≫ v)) := by
      rw [pullback.lift_fst]
      infer_instance
    exact IsImmersion.of_comp _ (pullback.fst A.π (inv j ≫ v))
  have cl := sourceClosedBase H.π g b
  exact gt.compactification (F.π ≫ j) u (inv j ≫ v) e H.π i ei b (pullback.fst H.π b ≫ g) n hn dim
#print axioms sourceProjectiveFibre
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
