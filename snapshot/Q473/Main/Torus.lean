import Q473.PrimeBridge.TorusAction
import Q473.Main.FixedModuli
import Q473.Variety.HomologyAction
import Q473.PrimeBridge.TorusOrder
import Q473.ModelBridge.Poincare
import Q473.Division.WeilToBound

noncomputable section
namespace Q473.Main
open AlgebraicGeometry CategoryTheory
open Q473.Variety Q473.Division Q473.PolarBridge Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge Q473.CountBridge Q473.Height

def IntegralComparison : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), HasIntegralTorusAction A

theorem IntegralComparison.complex (c : IntegralComparison)
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) :
    ∃ ι : AlgebraicClosure K →+* ℂ,
      Nonempty (A.ComplexPoints ι ≃+ (Fin (2*A.dim) → Additive Circle)) := by
  obtain ⟨ι, e, _⟩ := c A
  exact ⟨ι, ⟨e⟩⟩

theorem IntegralComparison.actions (c : IntegralComparison) : IntegralProductActions :=
  fun A => (c A).faithful

variable {g d : ℕ}

def betti (c : IntegralComparison) (i : Member g d) :
    MemberOrder i →+* Module.End ℤ (Fin (2*i.variety.dim) → ℤ) :=
  Classical.choose (integralTorusAction_realises (i := i) (c i.variety))

def bettiTorus (c : IntegralComparison) (i : Member g d) : TorusAction i (betti c i) :=
  Classical.choice (Classical.choose_spec
    (integralTorusAction_realises (i := i) (c i.variety))).2

def SimpleComparison (c : IntegralComparison) (g d : ℕ) : Prop :=
  ∀ i : Member g d, PoincareData i.variety (fun a : MemberOrder i =>
    matrixAction (betti c i) (homologyCoordinates (bettiTorus c i).rank) a)

def ComplexCM : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (B : AbelianVariety (AlgebraicClosure K)),
    SimpleCM B → ∃ j : AlgebraicClosure (AlgebraicClosure K) →+* ℂ,
      Nonempty (B.ComplexPoints j ≃+ (Fin (2 * B.dim) → Additive Circle))

theorem uniformity_of_torus
    (hg : 0 < g) (moduli : FixedModuli)
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData))
    (c : IntegralComparison)
    (simple : SimpleComparison c g d)
    (jz : ∀ j : Member g d, JordanZassenhaus.{1} (MemberOrder j) (Fin (2*g)))
    (productJZ : ProductJordanZassenhaus)
    (quotients : IndividualQuotients (betti c (g := g) (d := d))
      (familyRepresentation (fun i => memberEndGroup i) (torusFamily (betti c) (bettiTorus c))))
    (ht : ComplexCM)
    (hs : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), PoincareSplitting A)
    (hd : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), StableCMImageModel A)
    (hw : ∀ (K : Type) [Field K] [NumberField K], WeilDualityOver K)
    (lombardo : ℕ → ℕ → ℕ)
    (cm : ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
      LombardoFixed K p lombardo) :
    FieldPrimeClaim g d ∧ (∀ h, FieldCardinalityClaim g d h) ∧ DivisionClaim g d := by
  have geometry {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) :
      Nonempty (GeometricInputs A) := by
    obtain ⟨ι, ⟨e⟩⟩ := c.complex A
    obtain ⟨f, hf⟩ := c.actions A
    exact geometricInputs_of_endomorphisms A ι e (ht K) f hf (by simp) (hs A) (hd A)
  refine uniformity_of_fixed_moduli hg moduli (langFor_schemeHeight external) (betti c)
    (fun i => (bettiTorus c i).faithful) (fun i => (bettiTorus c i).rank)
    jz (fun i => (simple i).split) (torusFamily (betti c) (bettiTorus c)) c.actions
    productJZ quotients lombardo (fun A _ _ => Classical.choice (geometry A)) ?_ cm
  intro K _ _ A _ _ p hp
  exact imagePairings_of_weil A _ (hw K) p

end Q473.Main
