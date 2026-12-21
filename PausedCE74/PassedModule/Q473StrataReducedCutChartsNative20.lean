import Q473StrataReducedPositiveTreeNative15
namespace Q473Plus.Effect.Degree
open Q473Plus.Effect.FiniteProof Atlas Atlas.Query CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
set_option maxHeartbeats 4600000

theorem reducedCutChartsNative20 {K I : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    [Fintype I] {T : I → Type} [∀ i, Finite (T i)]
    (eqs : ∀ i, Set (MvPolynomial (T i) K)) (D : ℕ)
    (good : ∀ i e, 1 ≤ e → e ≤ D → (cutRanked (eqs i) e).family.FibreAt ℂ)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (ref : SimmonsTowsner (AlgebraicClosure K))
    (model : ∀ (d : Ranked K) (m : ℕ),
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      ∀ b, d.family.valid b → 0 < m →
      (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (u : Spec (CommRingCat.of Ω) ⟶ d.family.B),
        SmoothOfRelativeDimension m (pullback.snd d.family.π u)) → ChildTags.CertifiedPowerInput d) :
    ∃ b : I → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ D → Tree (cutRanked (eqs i) e) (b i e)) ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ D → ∀ {Y : Type} (chart : (Σ i, points (eqs i) L) → Y),
        Function.Surjective chart → Finite Y ∧ Nat.card Y ≤ ∑ i, degreeMaximum D (b i) := by
  classical
  have each (i : I) (e : ℕ) : ∃ n, 1 ≤ e → e ≤ D → Tree (cutRanked (eqs i) e) n := by
    by_cases h : 1 ≤ e ∧ e ≤ D
    · obtain ⟨n,t,_⟩ := reducedPositiveTreeNative15 _ (atlasCut (eqs i) e (good i e h.1 h.2))
        solvers citations ext ref model
      exact ⟨n,fun _ _ => t⟩
    · exact ⟨0,fun he hd => (h ⟨he,hd⟩).elim⟩
  choose b hb using each
  refine ⟨b,hb,?_⟩
  intro L _ _ _ hd Y chart cover
  exact cut_degree_charts eqs D b (fun i e lo hi => (hb i e lo hi).sound) hd chart cover
#print axioms reducedCutChartsNative20
end Q473Plus.Effect.Degree

namespace Q473Plus.Effect.Degree
open Q473Plus.Effect.FiniteProof Atlas Atlas.Query CategoryTheory.Limits
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily Ranked
open UniformBombieriLang.BirationalTypes
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
theorem reducedComplexChartsNative20 {R I : Type} [Field R] [NumberField R] [Algebra R ℂ] [Encodable R] [DecidableEq R]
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
    (model : ∀ (d : Ranked R) (m : ℕ),
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      ∀ b, d.family.valid b → 0 < m →
      (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (u : Spec (CommRingCat.of Ω) ⟶ d.family.B),
        SmoothOfRelativeDimension m (pullback.snd d.family.π u)) → ChildTags.CertifiedPowerInput d) :
    ∃ b : I → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ D → Tree (cutRanked (A i) e) (b i e)) ∧
      ∀ (L : Type) [Field L] [Algebra R L] [FiniteDimensional R L],
        Module.finrank R L ≤ D → ∀ {Y : Type} (chart : (Σ i, points (A i) L) → Y),
        Function.Surjective chart → Finite Y ∧ Nat.card Y ≤ ∑ i, degreeMaximum D (b i) := by
  apply reducedCutChartsNative20 A D _ solvers citations ext ref model
  intro i d _ _
  exact cut_general_at (A i) d ℂ (scheme_references citations) geometry (gt i)
#print axioms reducedComplexChartsNative20
end Q473Plus.Effect.Degree
