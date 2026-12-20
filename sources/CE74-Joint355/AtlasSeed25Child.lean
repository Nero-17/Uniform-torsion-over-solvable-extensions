import AtlasSeed24Child
import AtlasLocalTransport
namespace Q473Plus.Effect.FiniteProof.Project19
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
  Payload.GeometricFamily.Ranked.ChildTags Strat22 Topology Extend19
open CategoryTheory AlgebraicGeometry
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false

theorem seed25Child {K : Type} [Field K] (G : GeometricFamily K)
    (A : Ranked K) (ha : AtlasLocal A)
    (u : G.B ⟶ A.family.B) (v : G.X ⟶ A.family.X)
    [IsImmersion u] [IsImmersion v] [CompactSpace G.X] [CompactSpace G.B]
    (ft : LocallyOfFiniteType G.t) (fp : LocallyOfFiniteType G.π)
    (fb : AtlasFiniteSet (X := G.B) G.base)
    (fx : AtlasFiniteSet (X := G.X) G.total)
    (base : Set.MapsTo u G.base A.family.base)
    (total : Set.MapsTo v G.total A.family.total)
    (sq : v ≫ A.family.π = G.π ≫ u) :
    ChartBound G A.rank := by
  let w : ↥(closure G.base) → ↥(closure A.family.base) := fun x =>
    ⟨u x.val,(closure_minimal
      (show G.base ⊆ u ⁻¹' closure A.family.base from fun _ hx => subset_closure (base hx))
      (isClosed_closure.preimage u.continuous)) x.property⟩
  have ew : IsInducing w := IsInducing.subtypeVal.of_comp_iff.mp
    (u.isEmbedding.isInducing.comp IsInducing.subtypeVal)
  have dc : topologicalKrullDim ↥(closure G.base) < A.d :=
    lt_of_le_of_lt ew.topologicalKrullDim_le ha.dim
  let b : ↥G.base → ↥A.family.base := fun x => ⟨u x.val,base x.property⟩
  have eb : IsInducing b := IsInducing.subtypeVal.of_comp_iff.mp
    (u.isEmbedding.isInducing.comp IsInducing.subtypeVal)
  have db : topologicalKrullDim ↥G.base < A.d :=
    lt_of_le_of_lt eb.topologicalKrullDim_le A.base_dim
  have df : ∀ x ∈ G.base, topologicalKrullDim ↥(seed24Slice G x) < A.r := by
    intro x hx
    let t : ↥(seed24Slice G x) → ↥(seed24Slice A.family (u x)) := fun y =>
      ⟨⟨v y.val.val,by
        change (v ≫ A.family.π) y.val.val = u x
        rw [sq]
        exact congrArg (fun z : G.B => u z) (show G.π y.val.val = x from y.val.property)⟩,
        total y.property⟩
    have et : IsInducing t := by
      apply IsInducing.subtypeVal.of_comp_iff.mp
      apply IsInducing.subtypeVal.of_comp_iff.mp
      exact v.isEmbedding.isInducing.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
    exact lt_of_le_of_lt et.topologicalKrullDim_le (A.fibre_dim _ (base hx))
  let c : Ranked K := ⟨G,A.r,A.d,db,df⟩
  have good : G.FibreAt ℂ := FibreAt.immersion (F := A.family) ha.good (G := G)
    v (inferInstanceAs (IsImmersion v)) u sq
  have loc : AtlasLocal c := ⟨good,ft,fp,inferInstanceAs (CompactSpace G.X),
    inferInstanceAs (CompactSpace G.B),fb,fx,dc⟩
  exact ⟨c,rfl,loc,le_rfl,le_rfl⟩

#print axioms seed25Child
end Q473Plus.Effect.FiniteProof.Project19
