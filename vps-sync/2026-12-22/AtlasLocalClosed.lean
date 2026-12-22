import AtlasBaseOpen

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem AtlasLocal.closed {k : Type} [Field k] {a b : Ranked k} (ha : AtlasLocal a)
    (Z : TopologicalSpace.Closeds a.family.B) (hb : b.family = a.family.closedRebase Z)
    (dim : topologicalKrullDim ↥Z < b.d) : AtlasLocal b := by
  have := ha.t
  have := ha.π
  have := ha.compact
  have := ha.compactBase
  have nb : IsLocallyNoetherian a.family.B := LocallyOfFiniteType.isLocallyNoetherian a.family.t
  have nx : IsLocallyNoetherian a.family.X := LocallyOfFiniteType.isLocallyNoetherian a.family.π
  have ns : AlgebraicGeometry.IsNoetherian a.family.X := by constructor
  have bs : AlgebraicGeometry.IsNoetherian a.family.B := by constructor
  let j := (vanishingIdeal Z).subschemeι
  constructor <;> rw [hb]
  · exact ha.good.closedRebase Z
  · exact inferInstanceAs (LocallyOfFiniteType (j ≫ a.family.t))
  · exact inferInstanceAs (LocallyOfFiniteType (pullback.fst j a.family.π))
  · exact (pullback.snd j a.family.π).isEmbedding.toHomeomorph.symm.compactSpace
  · exact j.isEmbedding.toHomeomorph.symm.compactSpace
  · exact ha.base.pull j
  · exact ha.total.pull (pullback.snd j a.family.π)
  · exact lt_of_le_of_lt (topologicalKrullDim_subspace_le _ (closure (a.family.closedRebase Z).base))
      (lt_of_le_of_lt (a.family.closedRebaseDim Z) dim)

#print axioms AtlasLocal.closed
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
