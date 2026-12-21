import AtlasSourceEmptyCount
import CommonCertifiedFamily
namespace Q473Plus.Effect.Degree
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily Ranked
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof Atlas Atlas.Query
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
theorem atlasCertifiedCountValid {R I : Type} [Field R] [NumberField R] [Algebra R ℂ] [Encodable R] [DecidableEq R]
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
    (charts : ∀ (d : Ranked R) (m : ℕ),
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → (∃ b, d.family.valid b) → Ranked.ChildTags.CertifiedPowerInput d) :
    ∃ b : I → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ D → Tree (cutRanked (A i) e) (b i e)) ∧
      ∀ (L : Type) [Field L] [Algebra R L] [FiniteDimensional R L],
        Module.finrank R L ≤ D → ∀ {Y : Type} (chart : (Σ i, points (A i) L) → Y),
        Function.Surjective chart → Finite Y ∧ Nat.card Y ≤ ∑ i, degreeMaximum D (b i) := by
  apply atlasHitCountValid A D solvers citations ext geometry gt ref
  intro d m gi sm good ib ft hm valid
  exact (charts d m gi sm good ib ft hm valid).hit citations ref
#print axioms atlasCertifiedCountValid
end Q473Plus.Effect.Degree



