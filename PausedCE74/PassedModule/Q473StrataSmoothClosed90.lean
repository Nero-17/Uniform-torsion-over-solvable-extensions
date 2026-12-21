import Q473StrataSmoothRetained90
import AtlasPowerBase

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

theorem retainedSmoothClosedDrop90 {k : Type} [Field k] (A : GeometricFamily k)
    [IsIntegral A.B] [LocallyOfFinitePresentation A.π] [QuasiCompact A.π]
    [NoetherianSpace A.X] [CompactSpace A.B] [QuasiSeparatedSpace A.B]
    [Smooth (pullback.snd A.π (A.B.fromSpecStalk (genericPoint A.B)))]
    (D : A.B.Opens) (hD : genericPoint A.B ∈ D)
    (n : ℕ) (bound : topologicalKrullDim ↥A.B ≤ n) :
    ∃ W : A.B.Opens, W ≤ D ∧ genericPoint A.B ∈ W ∧ Smooth (A.rebase W.ι).π ∧
      IsClosed (W : Set A.B)ᶜ ∧ topologicalKrullDim ↥((W : Set A.B)ᶜ) < n ∧
      ∀ (Y : Type) [TopologicalSpace Y] (f : Y → ↥((W : Set A.B)ᶜ)), IsInducing f →
        topologicalKrullDim Y < n := by
  obtain ⟨W,sub,mem,_,sm,_⟩ := retainedSmoothIntersection90 A D hD
  have drop : topologicalKrullDim ↥((W : Set A.B)ᶜ) < n :=
    complement_dim_lt bound W.isOpen ⟨genericPoint A.B,mem⟩
  exact ⟨W,sub,mem,sm W le_rfl,W.isOpen.isClosed_compl,drop,
    fun _ _ _ hf => lt_of_le_of_lt hf.topologicalKrullDim_le drop⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
