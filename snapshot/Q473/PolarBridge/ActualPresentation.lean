import Q473.PolarBridge.MarkedComparison
import Q473.PolarBridge.ActualSplit

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.ModelBridge Q473.CountBridge AlgebraicGeometry CategoryTheory

variable {k K : Type} [Field k] [NumberField k] [Field K] {Y : Scheme.{0}}
    {y : Y ⟶ ptSpec k} {n u : ℕ} {B : AbelianVariety K}
    {F : IntermediateField K (AlgebraicClosure K)} {U : Type} [Field U] [Algebra ℚ U]

/-- The common level is selected before choosing the variety or any
intermediate field. The Siegel moduli problem has dimension parameter 32n. -/
theorem common_level (n : ℕ) : ∃ u : ℕ, 12 * (4 * (8 * n)) < 3 ^ u := by
  obtain ⟨u, hu⟩ := pow_unbounded_of_one_lt (12 * (4 * (8 * n))) (by decide : (1 : ℕ) < 3)
  exact ⟨u, hu⟩

/-- A split principally polarized ambient variety and its Betti and
level comparisons. The base of the level field is U, instantiated with
the carrier of F. Matrices of geometric isomorphisms are allowed over
the algebraic closure. -/
structure ZarhinData (y : Y ⟶ ptSpec k) (n u : ℕ) (B : AbelianVariety K)
    (F : IntermediateField K (AlgebraicClosure K)) (U : Type) [Field U] [Algebra ℚ U] where
  positive : 0 < n
  dimension : B.dim = n
  high : 12 * (4 * (8 * n)) < 3 ^ u
  X : AbelianVariety K
  ambient : X.dim = 8 * B.dim
  split : ActualSplit B X F
  [rosati : StarRing ↥(fixedEndRing X F)]
  [geometricRosati : StarRing ↥(geometricEndRing X)]
  compatible : ∀ x, includeMap X F (star x) = star (includeMap X F x)
  betti : BettiComparison ↥(fixedEndRing X F) (2 * X.dim)
  jz : RightJZ ↥(fixedEndRing X F)
  L : Type
  [field : Field L]
  [algQ : Algebra ℚ L]
  [algU : Algebra U L]
  [tower : IsScalarTower ℚ U L]
  [finite : FiniteDimensional U L]
  [galois : IsGalois U L]
  coordinates : LevelCoordinates U L (2 * X.dim) u
  [action : Module ↥(fixedEndRing X F) coordinates.T]
  ζ : L
  primitive : IsPrimitiveRoot ζ (3 ^ u)
  marking : ∀ [IsCyclotomicExtension {3 ^ u} ℚ k] (a : Algebra k L), letI := a
    IsScalarTower ℚ k L → algebraMap k L (IsCyclotomicExtension.zeta (3 ^ u) ℚ k) = ζ →
    MarkedComparison (FieldPoints y L) betti coordinates

theorem ZarhinData.presentation [IsCyclotomicExtension {3 ^ u} ℚ k]
    (D : ZarhinData y n u B F U) :
    Nonempty (Presentation y (16 * n) u U ↥(fixedEndRing B F)) := by
  letI := D.rosati
  letI := D.geometricRosati
  letI := D.field
  letI := D.algQ
  letI := D.algU
  letI := D.tower
  letI := D.finite
  letI := D.galois
  letI := D.action
  have rank : 2 * D.X.dim = 16 * n := by rw [D.ambient, D.dimension]; omega
  have hn := D.positive
  have hN : 0 < 2 * D.X.dim := by omega
  have hu : 0 < u := by
    by_contra! h
    have h0 : u = 0 := by omega
    have hlevel := D.high
    rw [h0, pow_zero] at hlevel
    omega
  obtain ⟨a, ht, hζ⟩ := D.coordinates.cyclotomic k D.ζ D.primitive
  letI := a
  letI := ht
  let comparison := D.marking a ht hζ
  rw [← rank]
  exact ⟨{
    L := D.L
    generators := D.coordinates.generators
    generate := D.coordinates.generate
    action := D.coordinates.action
    coordinates := D.coordinates.coordinates
    product := D.betti.toProduct hN D.split.split D.jz
      (comparison.moduli hu D.compatible) (comparison.moduli_level hu D.compatible)
  }⟩

end Q473.PolarBridge
end
