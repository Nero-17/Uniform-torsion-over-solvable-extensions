import AtlasBaseOpen
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private theorem atlasHitUniv (X : Scheme.{0}) : AtlasFiniteSet (X:=X) Set.univ := by
  refine ⟨Unit,inferInstance,fun _ => ⊤,fun _ => ⊤,fun x => ?_⟩
  exact ⟨fun _ => ⟨(),trivial,trivial⟩,fun _ => Set.mem_univ _⟩

theorem AtlasLocal.hit {k : Type} [Field k] {a b : Ranked k}
    (ha : AtlasLocal a) (U : a.family.X.Opens) (V : a.family.B.Opens)
    (hb : b.family = a.family.overHitComplement U V)
    (dim : topologicalKrullDim a.family.B < b.d) : AtlasLocal b := by
  have := ha.t
  have := ha.π
  have := ha.compact
  have := ha.compactBase
  have nb : IsLocallyNoetherian a.family.B := LocallyOfFiniteType.isLocallyNoetherian a.family.t
  have nx : IsLocallyNoetherian a.family.X := LocallyOfFiniteType.isLocallyNoetherian a.family.π
  have ns : AlgebraicGeometry.IsNoetherian a.family.X := by constructor
  have bs : AlgebraicGeometry.IsNoetherian a.family.B := by constructor
  let G : GeometricFamily k :=
    {a.family with base := (V : Set a.family.B), total := (U : Set a.family.X)ᶜ}
  let i := (G.totalIdeal U.isOpen.isClosed_compl).subschemeι
  let j := pullback.snd V.ι (i ≫ a.family.π)
  have emb := i.isEmbedding.comp j.isEmbedding
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [hb]
  · exact ha.good.hit U V
  · exact inferInstanceAs (LocallyOfFiniteType (V.ι ≫ a.family.t))
  · exact inferInstanceAs (LocallyOfFiniteType (pullback.fst V.ι (i ≫ a.family.π)))
  · exact emb.toHomeomorph.symm.compactSpace
  · exact V.ι.isEmbedding.toHomeomorph.symm.compactSpace
  · exact atlasHitUniv (a.family.overHitComplement U V).B
  · exact atlasHitUniv (a.family.overHitComplement U V).X
  · have bd : topologicalKrullDim (a.family.overHitComplement U V).B < b.d :=
      lt_of_le_of_lt (topologicalKrullDim_subspace_le _ (V : Set a.family.B)) dim
    exact lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) bd

#print axioms AtlasLocal.hit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
