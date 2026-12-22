import AtlasSeed23Ordered
import AtlasStrat23PointMap
import AtlasStrat23BaseDrop
import AtlasStrat23FibreDrop
import CommonStageTableDrops

namespace Q473Plus.Effect.FiniteProof.Project19
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
  Payload.GeometricFamily.Ranked.ChildTags Strat22 Topology Extend19
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1800000

def seed24Slice {K : Type} [Field K] (G : GeometricFamily K) (x : G.B) :=
  (Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {x}))

theorem seed24InducedBound {K L : Type} [Field K] [Field L]
    (G : GeometricFamily K) (A : Ranked L) (good : Good G)
    (base : ↥(closure G.base) → ↥A.family.base) (eb : IsInducing base)
    (fibres : ∀ x ∈ G.base, ∃ y ∈ A.family.base,
      ∃ v : ↥(seed24Slice G x) → ↥(seed24Slice A.family y), IsInducing v) :
    ChartBound G A.rank := by
  obtain ⟨H,r,d,bd,fd⟩ := A
  have db : (size G).2 ≤ d := base_reweight good
    (lt_of_le_of_lt eb.topologicalKrullDim_le bd)
  have dr : (size G).1 ≤ r := by
    apply leastFibreBound good
    intro x hx
    obtain ⟨y,hy,v,hv⟩ := fibres x hx
    exact lt_of_le_of_lt hv.topologicalKrullDim_le (fd y hy)
  obtain ⟨c,hc,t,e⟩ := attained good
  rw [← e] at db dr
  exact ⟨c,hc,t,dr,db⟩

variable {I : Type} {J : I → Type} {D : ℕ}
    {F : ℕ → Type} [∀ n, Field (F n)] {a : wideNode J D}
    (z : DiagramData J F a) (cs : ∀ j, ℕ → F j)
    (f : ∀ j, F j →+* F (j+1)) (N : ℕ → ℕ)
    {b : Ranked (F a.2.1)} {n : ℕ} (stage : Stage b n) (val : stage.Valid)
    (j : Fin n)
local notation "G" => Strat23Support.tableFamily J F cs f N
    (ProjectedTable.node (DiagramData.u z (Fin.val j)))
local notation "A" => Subtype.val (Stage.realizedBranch stage val (some j))

theorem seed24OrderedBound (good : Good G)
    (base : ↥(closure (G).base) → ↥(A).family.base) (eb : IsInducing base)
    (fibres : ∀ x ∈ (G).base, ∃ y ∈ (A).family.base,
      ∃ v : ↥(seed24Slice G x) → ↥(seed24Slice (A).family y), IsInducing v) :
    ChartBound G (A).rank :=
  seed24InducedBound G A good base eb fibres

#print axioms seed24InducedBound
#print axioms seed24OrderedBound
end Q473Plus.Effect.FiniteProof.Project19
