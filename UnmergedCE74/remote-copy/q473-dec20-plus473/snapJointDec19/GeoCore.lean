import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.OpenSubgroup

namespace Q473Plus.Cad

/-- The normal core gives a common finite-index normal refinement. -/
theorem geo_core_three {G : Type*} [Group G] (A B C : Subgroup G)
    [A.FiniteIndex] [B.FiniteIndex] [C.FiniteIndex] :
    (A ⊓ B ⊓ C).normalCore.Normal ∧
    (A ⊓ B ⊓ C).normalCore.FiniteIndex ∧
    (A ⊓ B ⊓ C).normalCore ≤ A ∧
    (A ⊓ B ⊓ C).normalCore ≤ B ∧
    (A ⊓ B ⊓ C).normalCore ≤ C := by
  have h := (A ⊓ B ⊓ C).normalCore_le
  exact ⟨inferInstance, inferInstance, h.trans (inf_le_left.trans inf_le_left),
    h.trans (inf_le_left.trans inf_le_right), h.trans inf_le_right⟩

end Q473Plus.Cad
