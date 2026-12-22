import CommonDominantFamily
import HilbertAffinePresentation
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
noncomputable def hilbertArity {K : Type} [Field K] {X : Scheme.{0}}
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    [∀ i, IsAffine (U.X i)] : U.I₀ → ℕ :=
  (hilbert_cover_presentation U p).choose

noncomputable def hilbertChartEquations {K : Type} [Field K] {X : Scheme.{0}}
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    [∀ i, IsAffine (U.X i)] : ∀ i, List (Formula K (Fin (hilbertArity U p i))) :=
  (hilbert_cover_presentation U p).choose_spec.choose

theorem hilbert_affine_family_count {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (chartsData : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertScopedFamily (L := L) H u U p families ambient valid orbit D))
    [Fintype U.I₀] [∀ i, IsAffine (U.X i)]
    (degree : ℕ)
    (solvers : primeSolverReference) (ext : NormalizedExtension)
    (geometry : ∀ {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of ℂ))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)], schnellOnModel t)
    (gt : ∀ i, ∀ {M : Type} [Field M] [Algebra ℂ M]
      (ι : K →+* ℂ) (y : algebraPoints (MvPolynomial.map ι '' hilbertEquations (hilbertChartEquations U p i)) M),
      GeneralType ℂ (IntermediateField.adjoin ℂ (Set.range y.val)))
    (ref : SimmonsTowsner (AlgebraicClosure K))
    (data : ∀ (d : Ranked K) (m : ℕ),
      AtlasLocal d → (∃ A : CommRingCat.{0}, Nonempty (d.family.B ≅ Spec A)) →
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → Ranked.ChildTags.DominantModelData d) :
    ∃ b : U.I₀ → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ degree → Tree (cutRanked (hilbertEquations (hilbertChartEquations U p i)) e) (b i e)) ∧
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p ∧ IsIso g ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ degree →
        Finite (markedPoints q L) ∧ Nat.card (markedPoints q L) ≤ degreeMaximum degree (fun e => ∑ i, b i e) := by
  obtain ⟨charts,base⟩ := (hilbert_cover_presentation U p).choose_spec.choose_spec
  exact dominant_family_count U p q refs H u families α field rep valid orbit D ok
    ambient chartsData (hilbertChartEquations U p) charts base degree solvers ext geometry gt ref data

#print axioms hilbert_affine_family_count
end Q473Plus.Effect.Payload
