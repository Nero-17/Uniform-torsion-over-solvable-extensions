import Q473.Division.Dimension
import Q473.Division.GeometricBound
import Q473.Division.Lombardo

/-! # Uniform prime bound from the geometric and arithmetic inputs -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety

namespace Q473.Division

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)

/-- The geometric data do not involve a prime. The retraction is required
only up to multiplication by a positive integer. -/
structure GeometricInputs where
  embedding : AlgebraicClosure K →+* ℂ
  torus : A.ComplexPoints embedding ≃+ (Fin (2 * A.dim) → Additive Circle)
  uniformisation : ∀ B : AbelianVariety (AlgebraicClosure K), SimpleCM B →
    ∃ ι : AlgebraicClosure (AlgebraicClosure K) →+* ℂ,
      Nonempty (B.ComplexPoints ι ≃+ (Fin (2 * B.dim) → Additive Circle))
  D : Type
  [group : Group D]
  [top : TopologicalSpace D]
  [sep : T1Space D]
  action : Field.absoluteGaloisGroup K →* D
  continuous : Continuous action
  red : action.range → Fin ((2 * A.dim)^2) → Fin ((2 * A.dim)^2) → ZMod 3
  red_injective : Function.Injective red
  retraction : ∀ (B : AbelianVariety (AlgebraicClosure K))
    (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points),
    SimpleCM B → RepresentedHom B A (Spec.map (CommRingCat.ofHom
      (algebraMap K (AlgebraicClosure K)))) f → f ≠ 0 →
    ∃ (n : ℕ) (r : A.Points →+ B.sections (CMBasePoint (AlgebraicClosure K))),
      0 < n ∧ (∀ x, r (f x) = n • x) ∧
      ∀ s ∈ action.ker, ∀ x, (f.comp r) (s • x) = s • (f.comp r) x
  descent : CMImageDescent A

attribute [instance] GeometricInputs.group GeometricInputs.top GeometricInputs.sep

variable (geo : GeometricInputs A) (p : ℕ) [Fact p.Prime]

/-- A possibly higher-level pairing suffices even at primes dividing a
polarisation degree. -/
def ImagePairings : Prop :=
  ∀ (B : AbelianVariety (AlgebraicClosure K))
    (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points),
    SimpleCM B → RepresentedHom B A (Spec.map (CommRingCat.ofHom
      (algebraMap K (AlgebraicClosure K)))) f → f ≠ 0 →
    ∀ hS : ∀ s ∈ geo.action.ker, ∀ x ∈ f.range, s • x ∈ f.range,
      HasPrimeEquivariantPairing geo.action.ker.subtype
        (rangeLayerAction geo.action.ker f.range hS p) p

theorem imageGeometry_of_inputs (hpair : ImagePairings A geo p) :
    ImageGeometry A p geo.action.ker := by
  refine imageGeometry_of_uniformisation_retraction A p geo.action.ker
    geo.uniformisation geo.retraction ?_ hpair
  intro B f hB hrep hf
  obtain ⟨j, ⟨t⟩⟩ := geo.uniformisation B hB
  obtain ⟨n, r, hn, hr, _⟩ := geo.retraction B f hB hrep hf
  exact dim_le_of_retraction A geo.embedding geo.torus B j t f r n hn hr

theorem section_seven
    (hg : 0 < A.dim) (d : ℕ) (hd : Module.finrank ℚ K ≤ d)
    (primeBound lombardo : ℕ → ℕ → ℕ)
    (hprime : NoGeometricCMFactor A → ∀ x : A.Points, x ≠ 0 → p • x = 0 →
      (∃ h, ∀ s ∈ Subgroup.derivedSeries (Field.absoluteGaloisGroup K) h, s • x = x) →
        p ≤ primeBound A.dim d)
    (hpair : ImagePairings A geo p) (hl : LombardoFixed K p lombardo)
    (hp : RasmussenTamagawaCondition A p) :
    p ≤ divisionPrimeBound A.dim d (3 ^ (((2 * A.dim)^2)^2))
      (primeBound A.dim d) lombardo :=
  geometric_rasmussen_tamagawa A p hg d hd geo.embedding geo.torus
    primeBound lombardo hprime geo.action geo.continuous geo.red geo.red_injective
    (imageGeometry_of_inputs A geo p hpair)
    (lombardoOnImages_of_descent A p lombardo geo.descent hl) hp

end Q473.Division
