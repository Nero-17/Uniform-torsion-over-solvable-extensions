import AtlasBaseOpen
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] {a b : Ranked k}

theorem AtlasLocal.openImageFacts (ha : AtlasLocal a) (U : a.family.X.Opens)
    (V : a.family.B.Opens) (le : U ≤ a.family.π ⁻¹ᵁ V) :
    let G := a.family.openImage U V le
    G.FibreAt ℂ ∧ LocallyOfFiniteType G.t ∧ LocallyOfFiniteType G.π ∧
      CompactSpace G.X ∧ CompactSpace G.B ∧
      AtlasFiniteSet (X := G.B) G.base ∧ AtlasFiniteSet (X := G.X) G.total := by
  have := ha.t
  have := ha.π
  have := ha.compact
  have := ha.compactBase
  have nb : IsLocallyNoetherian a.family.B := LocallyOfFiniteType.isLocallyNoetherian a.family.t
  have nx : IsLocallyNoetherian a.family.X := LocallyOfFiniteType.isLocallyNoetherian a.family.π
  have sb : AlgebraicGeometry.IsNoetherian a.family.B := by constructor
  have sx : AlgebraicGeometry.IsNoetherian a.family.X := by constructor
  have ft : LocallyOfFiniteType (a.family.π.resLE V U le) := by infer_instance
  exact ⟨ha.good.openImage U V le, inferInstanceAs (LocallyOfFiniteType (V.ι ≫ a.family.t)),
    ft, U.ι.isEmbedding.toHomeomorph.symm.compactSpace,
    V.ι.isEmbedding.toHomeomorph.symm.compactSpace, ha.base.pull V.ι, ha.total.pull U.ι⟩

theorem AtlasLocal.openImage (ha : AtlasLocal a) (U : a.family.X.Opens)
    (V : a.family.B.Opens) (le : U ≤ a.family.π ⁻¹ᵁ V)
    (hb : b.family = a.family.openImage U V le)
    (dim : topologicalKrullDim a.family.B < b.d) : AtlasLocal b := by
  have facts := ha.openImageFacts U V le
  dsimp only at facts
  rw [← hb] at facts
  obtain ⟨good,t,π,cx,cb,base,total⟩ := facts
  refine ⟨good,t,π,cx,cb,base,total,?_⟩
  rw [hb]
  exact lt_of_le_of_lt (V.ι.isEmbedding.isInducing.comp
    (show IsInducing (@Subtype.val _ (· ∈ closure (a.family.openImage U V le).base))
      from IsInducing.subtypeVal)).topologicalKrullDim_le dim

#print axioms AtlasLocal.openImage
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
