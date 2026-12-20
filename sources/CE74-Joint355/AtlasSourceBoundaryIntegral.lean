import AtlasSourceJointSmooth
import Q473Plus.Effect.CompactBoundary
import Q473Plus.Effect.SmoothReduced
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5000

theorem sourceBoundaryIntegral {M D B : Scheme.{0}} (π : M ⟶ B) [Smooth π]
    (j : D ⟶ M) [IsOpenImmersion j] [GeometricallyIntegral (j ≫ π)]
    (boundary : ∀ {E : Type} [Field E] (b : Spec (CommRingCat.of E) ⟶ B),
      ∃ r : ℕ, (∀ V ∈ irreducibleComponents ↥(pullback π b), r ≤ topologicalKrullDim ↥V) ∧
        topologicalKrullDim ↥((pullback.fst π b) ⁻¹' (Set.range j)ᶜ) < r) :
    GeometricallyIntegral π := by
  constructor
  intro E _ b Y l r sq
  obtain ⟨n,lower,drop⟩ := boundary b
  have red := Q473Plus.Effect.RankTables.smoothReduced (pullback.snd π b)
  have integ := fibre_integral_of_boundary π j b n lower drop
  exact IsIntegral.of_isIso sq.isoPullback.inv
#print axioms sourceBoundaryIntegral
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
