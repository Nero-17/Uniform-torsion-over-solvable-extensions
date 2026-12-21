import AtlasSourcePowerBaseOpen
import Q473Plus.Effect.CommonOpenGI
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5000
variable {K : Type} [Field K]

theorem sourceShrinkIntegral {B V : Scheme.{0}} (t : B ⟶ Spec (CommRingCat.of K))
    [GeometricallyIntegral t] (v : V ⟶ B) [IsOpenImmersion v] [Nonempty V] :
    GeometricallyIntegral (v ≫ t) := by
  have sur : Surjective (v ≫ t) := by
    obtain ⟨x⟩ := ‹Nonempty V›
    exact ⟨fun y => ⟨x,Subsingleton.elim _ _⟩⟩
  exact Q473Open.comp_open v t

theorem sourceShrinkPair {X H D B : Scheme.{0}}
    (p : X ⟶ B) (q : H ⟶ B) (d : D ⟶ B)
    (i : D ⟶ X) (j : D ⟶ H) [IsOpenImmersion i] [IsOpenImmersion j]
    (e : i ≫ p = d) (h : j ≫ q = d) (U : B.Opens) :
    ∃ (l : pullback d U.ι ⟶ X) (r : pullback d U.ι ⟶ pullback q U.ι),
      IsOpenImmersion l ∧ IsOpenImmersion r ∧
      l ≫ p = pullback.snd d U.ι ≫ U.ι ∧ r ≫ pullback.snd q U.ι = pullback.snd d U.ι := by
  rw [← h] at e ⊢
  refine ⟨pullback.fst _ _ ≫ i, (pullbackRightPullbackFstIso q U.ι j).inv ≫ pullback.snd _ _,
    inferInstance, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, e, pullback.condition]
  · simp only [Category.assoc,pullbackRightPullbackFstIso_inv_snd_snd]
#print axioms sourceShrinkPair
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
