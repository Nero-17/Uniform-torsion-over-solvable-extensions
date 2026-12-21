import Q473StrataTreeP
import Q473StrataClosureO
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency false

theorem smoothCancelMono21 {U V B : Scheme} (g : U ⟶ V) (j : V ⟶ B)
    [Mono j] (hs : Smooth (g ≫ j)) : Smooth g := by
  have sq : IsPullback (𝟙 U) g (g ≫ j) j := by
    refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst) ?_ ?_ ?_⟩⟩
    · intro s; simp
    · intro s
      apply (cancel_mono j).mp
      rw [Category.assoc]
      exact s.condition
    · intro s m h₁ _
      simpa using h₁
  exact MorphismProperty.of_isPullback sq hs

theorem smoothRebaseSubopenOfTest21 {k : Type} [Field k] (A : GeometricFamily k)
    [LocallyOfFinitePresentation A.π] {U V : A.B.Opens} (hUV : U ≤ V)
    (hV : A.π ⁻¹' (V : Set A.B) ⊆ A.π.smoothLocus) : Smooth (A.rebase U.ι).π := by
  change Smooth (pullback.fst U.ι A.π)
  apply smoothCancelMono21 (pullback.fst U.ι A.π) U.ι
  rw [pullback.condition]
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
  apply top_unique
  intro x _
  apply hV
  change A.π (pullback.snd U.ι A.π x) ∈ V
  have h := congrArg (fun t : pullback U.ι A.π ⟶ A.B => t x) (pullback.condition (f := U.ι) (g := A.π))
  change U.ι (pullback.fst U.ι A.π x) = A.π (pullback.snd U.ι A.π x) at h
  rw [← h]
  exact hUV (pullback.fst U.ι A.π x).property

theorem retainedFamilySmooth21 {k : Type} [Field k] (A : GeometricFamily k)
    [IsIntegral A.B] [LocallyOfFinitePresentation A.π] [QuasiCompact A.π]
    [NoetherianSpace A.X] [CompactSpace A.B] [QuasiSeparatedSpace A.B]
    [Smooth (pullback.snd A.π (A.B.fromSpecStalk (genericPoint A.B)))] :
    ∃ V : A.B.Opens, genericPoint A.B ∈ V ∧ ∀ U : A.B.Opens, U ≤ V →
      Smooth (A.rebase U.ι).π := by
  obtain ⟨V,ho,hη,inside,_⟩ := largestSmoothBaseOfPullback A.π
  exact ⟨⟨V,ho⟩,hη,fun U hu => smoothRebaseSubopenOfTest21 A hu inside⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
