import ComponentCover65
import AtlasBaseOpen
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry

theorem effectiveComponentCover68 {K : Type} [Field K] {a : Ranked K}
    (ha : AtlasLocal a) (b : a.family.B) :
    let F := ↥(Subtype.val ⁻¹' a.family.total : Set ↥(a.family.π ⁻¹' {b}))
    ∃ S : Finset (Set F), (↑S : Set (Set F)) = irreducibleComponents F ∧
      (∀ x : F, ∃ C ∈ S, x ∈ C) ∧
      (∀ C ∈ S, IsIrreducible C ∧ IsClosed C) ∧
      (IsEmpty F → S = ∅) := by
  intro F
  letI := ha.t
  letI := ha.π
  letI := ha.compact
  letI : IsLocallyNoetherian a.family.B :=
    LocallyOfFiniteType.isLocallyNoetherian a.family.t
  letI : IsLocallyNoetherian a.family.X :=
    LocallyOfFiniteType.isLocallyNoetherian a.family.π
  letI : AlgebraicGeometry.IsNoetherian a.family.X := by constructor
  exact componentCover65 F

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
