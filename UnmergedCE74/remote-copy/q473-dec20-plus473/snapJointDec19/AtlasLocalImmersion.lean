import AtlasBaseOpen
import AtlasPromisedTree
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem AtlasLocal.immersion {K : Type} [Field K] {a b : Ranked K}
    (ha : AtlasLocal a) {Y : Scheme.{0}} (j : Y ⟶ a.family.X) [IsImmersion j]
    (hb : b.family = ⟨Y,a.family.B,j ≫ a.family.π,a.family.t,
      a.family.base,j ⁻¹' a.family.total⟩) (hd : b.d = a.d) : AtlasLocal b := by
  have := ha.t
  have := ha.π
  have := ha.compact
  have nb : IsLocallyNoetherian a.family.B := LocallyOfFiniteType.isLocallyNoetherian a.family.t
  have nx : IsLocallyNoetherian a.family.X := LocallyOfFiniteType.isLocallyNoetherian a.family.π
  have ns : AlgebraicGeometry.IsNoetherian a.family.X := by constructor
  constructor <;> rw [hb]
  · exact ha.good.immersion (G := ⟨Y,a.family.B,j ≫ a.family.π,a.family.t,
      a.family.base,j ⁻¹' a.family.total⟩) j (inferInstanceAs (IsImmersion j))
      (𝟙 a.family.B) (Category.comp_id (j ≫ a.family.π)).symm
  · exact ha.t
  · exact inferInstanceAs (LocallyOfFiniteType (j ≫ a.family.π))
  · exact j.isEmbedding.toHomeomorph.symm.compactSpace
  · exact ha.compactBase
  · exact ha.base
  · exact ha.total.pull j
  · rw [hd]
    exact ha.dim
#print axioms AtlasLocal.immersion
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
