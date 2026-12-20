import AtlasTowerFinite
import Q473Plus.Effect.FibreGeometry
import Q473Plus.Effect.ComplexAffine

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

private theorem powerUniv (X : Scheme.{0}) : AtlasFiniteSet (X := X) Set.univ := by
  refine ⟨Unit, inferInstance, fun _ => ⊤, fun _ => ⊤, fun x => ?_⟩
  exact ⟨fun _ => ⟨(), trivial, trivial⟩, fun _ => trivial⟩

theorem Stage.atlasPower {k : Type} [Field k] {a : Ranked k} (ha : AtlasLocal a)
    {n : ℕ} (s : Stage a n) (h : s.Valid) (i : Fin n) :
    AtlasLocal (s.realizedBranch h (some i)).val := by
  let F := a.family.powers.fibrePart s.V i.val
  have op : IsOpen F.base := (h.op i.val i.isLt.le).1
  have cl : IsClosed F.total := (h.op _ i.isLt).1.isClosed_compl
  have := ha.π
  have ft : LocallyOfFiniteType F.t := (ha.tower i.val).1
  have fp : LocallyOfFiniteType F.π := by
    change LocallyOfFiniteType (pullback.fst (a.family.powers.q i.val) a.family.π)
    infer_instance
  have cb : CompactSpace F.B := (ha.tower i.val).2.1
  have cx : CompactSpace F.X := (ha.tower (i.val + 1)).2.1
  have nb : IsLocallyNoetherian F.B := LocallyOfFiniteType.isLocallyNoetherian F.t
  have nx : IsLocallyNoetherian F.X := LocallyOfFiniteType.isLocallyNoetherian F.π
  have sb : AlgebraicGeometry.IsNoetherian F.B := by constructor
  have sx : AlgebraicGeometry.IsNoetherian F.X := by constructor
  let U := F.openBase op
  let j := (F.totalIdeal cl).subschemeι
  have compactB : CompactSpace U.toScheme :=
    U.ι.isEmbedding.toHomeomorph.symm.compactSpace
  have compactX : CompactSpace (F.closedOverOpen op cl).X :=
    (j.isEmbedding.comp (pullback.snd U.ι (j ≫ F.π)).isEmbedding).toHomeomorph.symm.compactSpace
  refine ⟨s.branchComplex h ha.good (some i), F.closedOverOpen_t_lft op cl,
    F.closedOverOpen_π_lft op cl, compactX, compactB, powerUniv _, powerUniv _, ?_⟩
  exact lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) (s.realizedFibreBounds h i).1

#print axioms Stage.atlasPower
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
