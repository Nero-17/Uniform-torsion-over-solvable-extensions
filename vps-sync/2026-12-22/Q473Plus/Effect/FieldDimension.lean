import Q473Plus.Effect.FamilySeed
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
theorem stageFibreDimension {K : Type} [Field K] (F : GeometricFamily K) (m : ℕ)
    (dim : ∀ (L : Type) [Field L] (x : Spec (CommRingCat.of L) ⟶ F.B),
      topologicalKrullDim ↥(pullback x F.π) ≤ m)
    (i : ℕ) (b : F.powers.W i) :
    topologicalKrullDim ↥(F.powers.p i ⁻¹' {b}) ≤ m := by
  let x := (F.powers.W i).fromSpecResidueField b
  let e : (F.powers.p i).fiber b ≅ pullback (x ≫ F.powers.q i) F.π :=
    pullbackSymmetry (F.powers.p i) x ≪≫ pullbackRightPullbackFstIso (F.powers.q i) F.π x
  rw [← IsHomeomorph.topologicalKrullDim_eq _ ((F.powers.p i).fiberHomeo b).isHomeomorph,
      IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]
  exact dim ((F.powers.W i).residueField b) (x ≫ F.powers.q i)
#print axioms stageFibreDimension
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
