import Q473.Main.Division
import Q473.PrimeBridge.Both
import Q473.ModelBridge.MemberOpen
import Q473.PolarBridge.Representatives
import Q473.CountBridge.SchemeHeight

noncomputable section
namespace Q473.Main
open AlgebraicGeometry CategoryTheory
open Q473.Variety Q473.Division Q473.PolarBridge Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge Q473.CountBridge Q473.Height

/-- The combined implication with the geometric and arithmetic inputs displayed. -/
theorem uniformity_from_comparisons
    {g d N u : ℕ} (hg : 0 < g)
    {k : Type} [Field k] [NumberField k] {Y : Scheme.{0}} (y : Y ⟶ ptSpec k)
    {admissible : Problem k → Prop}
    (models : HasEligibleWeilModels y (endDegree g d * levelBound N u) admissible)
    {target : ∀ (T Z : Scheme.{0}), (Z ⟶ T) → Prop}
    (geometry : HasStratifications admissible target)
    (lang : LangFor target)
    (D : Presentations y N u g d)
    {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
    [∀ i, Module.Free ℤ (H i)] [∀ i, Module.Finite ℤ (H i)]
    (ρ : ∀ i : Member g d, MemberOrder i →+* Module.End ℤ (H i))
    (faithful : ∀ i, Function.Injective (ρ i))
    (rank : ∀ i, Module.finrank ℤ (H i) = 2*g)
    (jz : ∀ j : Member g d, JordanZassenhaus.{1} (MemberOrder j) (Fin (2*g)))
    (decomp : ∀ i : Member g d, SplitHomology i.variety
      (fun a : MemberOrder i => matrixAction (ρ i) (homologyCoordinates (rank i)) a))
    (E : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
      (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) → LayerCoordinates p (Fin (2*g)) i.variety.Points)
    (hq : TateAllLevels.{1} ρ (fun i => memberEndGroup i)
      (familyRepresentation (fun i => memberEndGroup i) E))
    (lombardo : ℕ → ℕ → ℕ)
    (comparison : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
      A.dim = g → Module.finrank ℚ K ≤ d →
      ∃ ι : AlgebraicClosure K →+* ℂ,
        Nonempty (A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle)))
    (images : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
      A.dim = g → Module.finrank ℚ K ≤ d → ∀ p : ℕ, ∀ [Fact p.Prime],
      ∃ (D : Type) (_ : Group D) (_ : TopologicalSpace D) (_ : T1Space D)
        (ρ : Field.absoluteGaloisGroup K →* D), Continuous ρ ∧
        (∃ red : ρ.range → Fin ((2*A.dim)^2) → Fin ((2*A.dim)^2) → ZMod 3,
          Function.Injective red) ∧ ImageGeometry A p ρ.ker)
    (cm : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
      A.dim = g → Module.finrank ℚ K ≤ d → ∀ p : ℕ, ∀ [Fact p.Prime],
      LombardoOnImages A p lombardo) :
    FieldPrimeClaim g d ∧ (∀ h, FieldCardinalityClaim g d h) ∧ DivisionClaim g d := by
  letI : ∀ i : Member g d, Module.Free ℤ (MemberOrder i) :=
    fun i => (endomorphismOrder_free_finite (ρ i) (faithful i)).1
  letI : ∀ i : Member g d, Module.Finite ℤ (MemberOrder i) :=
    fun i => (endomorphismOrder_free_finite (ρ i) (faithful i)).2
  obtain ⟨s, hs, cover⟩ := finite_geometric_orders y models geometry
    lang D ρ faithful rank
  let b := fun i => homologyCoordinates (rank i)
  have hc : ComplexComparison g d :=
    fun i => comparison i.variety i.dimension i.degree
  obtain ⟨hB, hp, ht⟩ := both_of_layer_coordinates ρ
    (fun i => memberEndGroup i) E b s hs cover (fun i _ => jz i)
    (member_regular ρ b decomp) hq hc
  exact ⟨fieldPrimeClaim_of_primeClaim hp,
    fun h => fieldCardinalityClaim_of_cardinalityClaim (ht h),
    division_of_support hg hB lombardo comparison images cm⟩

end Q473.Main
