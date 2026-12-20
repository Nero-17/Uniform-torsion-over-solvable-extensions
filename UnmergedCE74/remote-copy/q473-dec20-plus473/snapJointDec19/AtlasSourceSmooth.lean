import Q473Plus.Effect.RelativeSmooth
import Q473Plus.Effect.BaseChangeRank
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4500

theorem sourceSmooth {K : Type} [Field K] [CharZero K] (a : Ranked K)
    [IsIntegral a.family.B] [LocallyOfFiniteType a.family.t]
    {d : ℕ} (dim : topologicalKrullDim a.family.B ≤ d) :
    ∃ U : a.family.B.Opens, Dense (U : Set a.family.B) ∧
      Smooth (U.ι ≫ a.family.t) ∧
      topologicalKrullDim (a.family.closedRebase
        ⟨(U : Set a.family.B)ᶜ, U.isOpen.isClosed_compl⟩).B < d := by
  have dom : IsDominant a.family.t := by
    constructor
    intro x
    obtain ⟨b⟩ := (inferInstance : Nonempty a.family.B)
    exact subset_closure ⟨b, Subsingleton.elim _ _⟩
  obtain ⟨dense, sm⟩ := denseSmoothRestriction a.family.t (𝟙 (Spec (CommRingCat.of K)))
  refine ⟨a.family.t.smoothLocus, dense, sm, ?_⟩
  exact lt_of_le_of_lt (a.family.closedRebaseDim _)
    (complement_dim_lt dim a.family.t.smoothLocus.isOpen dense.nonempty)
#print axioms sourceSmooth
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
