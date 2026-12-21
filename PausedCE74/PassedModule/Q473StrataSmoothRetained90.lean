import Q473StrataClosureP

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

theorem retainedSmoothIntersection90 {k : Type} [Field k] (A : GeometricFamily k)
    [IsIntegral A.B] [LocallyOfFinitePresentation A.π] [QuasiCompact A.π]
    [NoetherianSpace A.X] [CompactSpace A.B] [QuasiSeparatedSpace A.B]
    [Smooth (pullback.snd A.π (A.B.fromSpecStalk (genericPoint A.B)))]
    (D : A.B.Opens) (hD : genericPoint A.B ∈ D) :
    ∃ W : A.B.Opens, W ≤ D ∧ genericPoint A.B ∈ W ∧
      A.π ⁻¹' (W : Set A.B) ⊆ A.π.smoothLocus ∧
      (∀ U : A.B.Opens, U ≤ W → Smooth (A.rebase U.ι).π) ∧
      ∀ U : A.B.Opens, U ≤ D → A.π ⁻¹' (U : Set A.B) ⊆ A.π.smoothLocus → U ≤ W := by
  obtain ⟨V,op,hη,inside,maximal⟩ := largestSmoothBaseOfPullback A.π
  let L : A.B.Opens := ⟨V,op⟩
  refine ⟨D ⊓ L,inf_le_left,⟨hD,hη⟩,?_,?_,?_⟩
  · intro x hx
    exact inside (show x ∈ A.π ⁻¹' V from hx.2)
  · intro U hU
    exact smoothRebaseSubopenOfTest21 A (show U ≤ L from hU.trans inf_le_right) inside
  · intro U hu hs
    exact le_inf hu (maximal U U.isOpen hs)

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
