import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.OpenSubgroup

namespace Q473Plus.Cad

theorem period26_open_core {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (M : Subgroup G) (oM : IsOpen (M : Set G)) :
    IsOpen (M.normalCore : Set G) ∧ Finite (G ⧸ M.normalCore) := by
  letI : M.FiniteIndex :=
    Subgroup.finiteIndex_iff_finite_quotient.mpr (M.quotient_finite_of_isOpen oM)
  exact ⟨M.normalCore.isOpen_of_isClosed_of_finiteIndex
    (M.normalCore_isClosed (M.isClosed_of_isOpen oM)), inferInstance⟩

end Q473Plus.Cad
