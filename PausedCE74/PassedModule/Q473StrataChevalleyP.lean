import Q473StrataChevalleyO
import Q473StrataOpenO

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory TopologicalSpace

theorem largestSmoothBaseGeneric {X B : Scheme} (f : X ⟶ B)
    [IsIntegral B] [LocallyOfFinitePresentation f] [QuasiCompact f]
    [NoetherianSpace X] [CompactSpace B] [QuasiSeparatedSpace B]
    (aboveBase : ∀ x : X, f x = genericPoint B → x ∈ f.smoothLocus) :
    ∃ V : Set B, IsOpen V ∧ genericPoint B ∈ V ∧ f ⁻¹' V ⊆ f.smoothLocus ∧
      ∀ W : Set B, IsOpen W → f ⁻¹' W ⊆ f.smoothLocus → W ⊆ V := by
  refine largestSmoothBaseOpen21 f (genericPoint B) ?_ aboveBase ?_
  · intro U hU ne
    exact ((genericPoint_spec B).mem_open_set_iff hU).mpr (by simpa using ne)
  · have hc : IsRetrocompact (f.smoothLocus : Set X) :=
      fun _ _ _ => NoetherianSpace.isCompact _
    exact chevalleyPieces f (hc.isConstructible f.smoothLocus.isOpen).compl

#print axioms largestSmoothBaseGeneric
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

