import CommonSmoothCount
import CommonDominantSection
namespace Q473Plus.Effect.Degree
open Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily Ranked
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof Atlas Atlas.Query
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.ringR Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.alg
theorem smoothDominantCount {R I : Type} [Field R] [NumberField R] [Algebra R ℂ] [Encodable R] [DecidableEq R]
    [Fintype I] {J : I → Type} [∀ i, Finite (J i)]
    (A : ∀ i, Set (MvPolynomial (J i) R)) (D : ℕ)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (geometry : ∀ {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of ℂ))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)], schnellOnModel t)
    (gt : ∀ i, ∀ {K : Type} [Field K] [Algebra ℂ K]
      (ι : R →+* ℂ) (y : algebraPoints (MvPolynomial.map ι '' A i) K),
      GeneralType ℂ (IntermediateField.adjoin ℂ (Set.range y.val)))
    (ref : SimmonsTowsner (AlgebraicClosure R))
    (complexRef : SimmonsTowsner ℂ)
    (empty : ∀ {L : Type} [Field L] [NumberField L] {Y : Scheme.{0}}
      (t : Y ⟶ Spec (CommRingCat.of L)), emptyLogReference t)
    (charts : ∀ (d : Ranked R) (m : ℕ),
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      Smooth d.family.t → GeometricallyIntegral d.family.t → 0 < m → (∃ b, d.family.valid b) →
      ChildTags.DominantSectionInput d) :
    ∃ b : I → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ D → Tree (cutRanked (A i) e) (b i e)) ∧
      ∀ (L : Type) [Field L] [Algebra R L] [FiniteDimensional R L],
        Module.finrank R L ≤ D → ∀ {Y : Type} (chart : (Σ i, points (A i) L) → Y),
        Function.Surjective chart → Finite Y ∧ Nat.card Y ≤ ∑ i, degreeMaximum D (b i) := by
  apply atlasHitCountSmoothSeed A D solvers citations ext geometry gt ref
  intro d m gi sm good ib ft st it hm valid seeds
  have src := charts d m gi sm good ib ft st it hm valid
  have smooth := sm.smooth
  exact ChildTags.dominantSectionHit d seeds citations ref complexRef empty src
#print axioms smoothDominantCount
end Q473Plus.Effect.Degree

