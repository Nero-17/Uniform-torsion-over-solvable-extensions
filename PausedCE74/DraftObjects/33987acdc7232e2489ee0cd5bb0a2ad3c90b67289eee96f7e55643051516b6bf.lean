import AtlasStrat23FibreOpen
import Q473HilbertBranchStructureIntegral
open AlgebraicGeometry TopologicalSpace Topology
namespace Q473Plus.Effect.Payload

theorem hilbertStrictClosure473 {Y : Scheme.{0}} [IsIntegral Y] {n : ℕ}
    (dim : topologicalKrullDim (closure ({genericPoint Y} : Set Y)) = n)
    (y : Y) (hy : y ≠ genericPoint Y) :
    topologicalKrullDim (closure ({y} : Set Y)) <
      topologicalKrullDim (closure ({genericPoint Y} : Set Y)) := by
  rw [dim]
  have all : closure ({genericPoint Y} : Set Y) = Set.univ := genericPoint_spec Y
  rw [all] at dim
  have bound : topologicalKrullDim Y ≤ n :=
    (Homeomorph.Set.univ Y).symm.isInducing.topologicalKrullDim_le.trans dim.le
  have ne : ((closure ({y} : Set Y))ᶜ).Nonempty := by
    refine ⟨genericPoint Y, ?_⟩
    intro h
    have hs : y ⤳ genericPoint Y := specializes_iff_mem_closure.mpr h
    exact hy (hs.antisymm (genericPoint_specializes y)).eq
  exact FiniteProof.Strat22.fibreAvoidDim bound isClosed_closure.isOpen_compl ne
    (fun z : closure ({y} : Set Y) => z.val) IsInducing.subtypeVal
    (fun z h => h z.property)
end Q473Plus.Effect.Payload
