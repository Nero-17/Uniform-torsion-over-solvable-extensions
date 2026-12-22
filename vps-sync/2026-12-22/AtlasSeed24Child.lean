import AtlasSeed24OrderedBounds
import AtlasPowerBase
namespace Q473Plus.Effect.FiniteProof.Project19
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
  Payload.GeometricFamily.Ranked.ChildTags Strat22 Topology Extend19
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 3000000

theorem seed24SubfamilyBound {K L : Type} [Field K] [Field L]
    (G : GeometricFamily K) (A : Ranked L) (good : Good G)
    (u : G.B → A.family.B) (v : G.X → A.family.X)
    (hu : IsInducing u) (hv : IsInducing v)
    (base : Set.MapsTo u (closure G.base) A.family.base)
    (total : Set.MapsTo v G.total A.family.total)
    (sq : ∀ x, A.family.π (v x) = u (G.π x)) :
    ChartBound G A.rank := by
  let b : ↥(closure G.base) → ↥A.family.base := fun x => ⟨u x.val,base x.property⟩
  refine seed24InducedBound G A good b
    (IsInducing.subtypeVal.of_comp_iff.mp (hu.comp IsInducing.subtypeVal)) ?_
  intro x hx
  refine ⟨u x,base (subset_closure hx),?_⟩
  let t : ↥(seed24Slice G x) → ↥(seed24Slice A.family (u x)) := fun y =>
    ⟨⟨v y.val.val,(sq y.val.val).trans
      (congrArg u (show G.π y.val.val = x from y.val.property))⟩,total y.property⟩
  refine ⟨t,?_⟩
  apply IsInducing.subtypeVal.of_comp_iff.mp
  apply IsInducing.subtypeVal.of_comp_iff.mp
  exact hv.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal)

variable {I : Type} {J : I → Type} {D : ℕ}
    {F : ℕ → Type} [∀ n, Field (F n)] {a : wideNode J D}
    (z : DiagramData J F a) (cs : ∀ j, ℕ → F j)
    (f : ∀ j, F j →+* F (j+1)) (N : ℕ → ℕ)
    {b : Ranked (F a.2.1)} {n : ℕ} (stage : Stage b n) (val : stage.Valid)
local notation "G" => Strat23Support.tableFamily J F cs f N z.first
local notation "A" => Subtype.val (Stage.realizedBranch stage val none)

theorem seed24FirstBound (good : Good G)
    (u : (G).B → (A).family.B) (v : (G).X → (A).family.X)
    (hu : IsInducing u) (hv : IsInducing v)
    (base : Set.MapsTo u (closure (G).base) (A).family.base)
    (total : Set.MapsTo v (G).total (A).family.total)
    (sq : ∀ x, (A).family.π (v x) = u ((G).π x)) :
    ChartBound G (A).rank :=
  seed24SubfamilyBound G A good u v hu hv base total sq

#print axioms seed24SubfamilyBound
#print axioms seed24FirstBound
end Q473Plus.Effect.FiniteProof.Project19
