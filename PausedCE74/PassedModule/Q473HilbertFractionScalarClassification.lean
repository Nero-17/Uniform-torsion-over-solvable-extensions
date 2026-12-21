import Q473HilbertFractionScalarMap
import Q473HilbertChartIdealFraction
import Q473HilbertBranchOpenCoordinates
import Q473HilbertBranchPolynomialClassification
import Q473HilbertAdjoinFromPolynomial
import Q473HilbertBranchSubalgebraUniversal
import Q473HilbertLocalEntryUniversal
open AlgebraicGeometry.Scheme.IdealSheafData
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
attribute [local instance] specializationOrder

open Q473Plus.Effect.FiniteProof.Strat23Support

open Q473Plus.HilbertConeGraph
theorem hilbert_fraction_scalar_classification473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    [∀ W : irreducibleComponents X, QuasiSober W.val]
    [∀ y : Y, QuasiSober (closure ({y} : Set Y))]
    {d : ℕ} (V : Y.OpenCover.{0})
    (B T : V.I₀ → Type) [∀ i, Finite (B i)] [∀ i, Finite (T i)]
    (E : ∀ i, List (MvPolynomial (B i ⊕ T i) K))
    (g : ∀ i, MvPolynomial (B i ⊕ T i) K)
    (small : ∀ i, Nat.card (B i ⊕ T i) ≤ d)
    (e : ∀ i, V.X i ≅ (chartFamily (E i) (g i)).X)
    (branchChart : ∀ S : Closeds X, (S : Set X) ∈ irreducibleComponents X →
      ∀ [IsIntegral (vanishingIdeal S).subscheme],
        letI := baseField ((vanishingIdeal S).subschemeι ≫ p)
        ∃ (R A : Type) (cr : CommRing R) (ca : CommRing A)
          (kr : Algebra K R) (ka : Algebra K A) (I : Ideal R) (_ : I.IsPrime)
          (ra : Algebra (R ⧸ I) A) (_ : IsScalarTower K (R ⧸ I) A)
          (g : R) (_ : IsLocalization.Away (Ideal.Quotient.mk I g) A)
          (af : Algebra A (vanishingIdeal S).subscheme.functionField)
          (_ : IsFractionRing A (vanishingIdeal S).subscheme.functionField)
          (_ : ∀ k : K, algebraMap K (vanishingIdeal S).subscheme.functionField k =
            algebraMap A (vanishingIdeal S).subscheme.functionField (algebraMap K A k))
          (f : MvPolynomial (Fin d) K →ₐ[K] R),
          g ∉ I ∧ ∀ q, (∃ n : ℕ, g ^ n * f q ∈ I) → q = 0)
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      HilbertLocalEntryWitness473 (L := L) H u U p families ambient valid orbit D)
    :
    ∃ A : H.Family p, (∀ i, H.familyAlong473 A (U.f i) = families i) ∧
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p ∧ IsIso g ∧
      (H.classify p A).val = g ∧
      (∀ (T : Scheme.{0}) (t : T ⟶ Spec (.of K)) (B : H.Family t),
        ∃! h : T ⟶ X, h ≫ p = t ∧
          (H.classify _ (H.familyAlong473 A h)).val = (H.classify t B).val) ∧
      ∀ (L : Type) [Field L] [Algebra K L],
        Function.Bijective (fun z : markedPoints p L => H.fibre A z) := by
  refine hilbert_branch_polynomial_classification473 U p q refs H u families (d := d)
    V B T E g small e ?_ α field rep valid orbit D ok ambient embedded
  intro S hS hIntegral
  letI := baseField ((vanishingIdeal S).subschemeι ≫ p)
  obtain ⟨R, A, cr, ca, kr, ka, I, prime, ra, tower, g, loc, af, frac, base, f, hg, hs⟩ :=
    branchChart S hS
  letI : IsScalarTower K A (vanishingIdeal S).subscheme.functionField :=
    hilbertScalarTower473 base
  exact hilbertChartIdealFraction473 (A := A) (E := (vanishingIdeal S).subscheme.functionField)
    I g hg f hs

#print axioms hilbert_fraction_scalar_classification473


end Q473Plus.Effect.Payload
