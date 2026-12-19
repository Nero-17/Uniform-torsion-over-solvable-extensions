import Q473.Main.FineLevel
import Q473.PolarBridge.FourthModuli
import Q473.PolarBridge.WeilRoot

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.ModelBridge Q473.CountBridge Q473.Height Q473.Main
  AlgebraicGeometry CategoryTheory

/-- The fixed-order Jordan–Zassenhaus input is independent of the level. -/
def OppositeOrderJZ : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : AbelianVariety K)
    (F : IntermediateField K (AlgebraicClosure K)), FiniteDimensional K F →
      RightJZ ↥(fixedEndRing X F)

/-- Geometric theorems used for the fine moduli space. Both torus bases
and the integral Rosati identity precede the level. The same geometric
Weil root works over all finite intermediate fields. -/
def SymplecticUniformisation : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ Z : ∀ (K : Type) [Field K] [NumberField K] (B : AbelianVariety K),
      B.dim = n → PolarizedSources B,
    ∃ P : ∀ (K : Type) [Field K] [NumberField K] (B : AbelianVariety K) (h : B.dim = n),
      PolarizedTorus (Z K B h),
    (∀ (K : Type) [Field K] [NumberField K] (B : AbelianVariety K) (h : B.dim = n),
      (Z K B h).IntegralAdjoint) ∧
    ∀ u : ℕ, 12 * (4 * (8 * n)) < 3 ^ u →
      ∃ (k : Type) (_ : Field k) (_ : NumberField k)
        (_ : IsCyclotomicExtension {3 ^ u} ℚ k)
        (Y : Scheme.{0}) (y : Y ⟶ ptSpec k),
        LocallyOfFiniteType y ∧ QuasiCompact y ∧ IsSeparated y ∧
        GeometricGeneralType y ∧ WeilModels y ∧
        ∀ (K : Type) [Field K] [NumberField K] (B : AbelianVariety K) (h : B.dim = n),
          ∀ ζ : AlgebraicClosure K, (P K B h).embedding ζ = complexWeilRoot (3 ^ u) →
            (P K B h).WeilEquivariance u ζ ∧
            ∀ (F : IntermediateField K (AlgebraicClosure K)), FiniteDimensional K F →
              (P K B h).ClassifiesOver F u ζ y

theorem fineLevelModels_of_symplectic_uniformisation
    (uniform : SymplecticUniformisation) (jz : OppositeOrderJZ) : FineLevelModels := by
  intro n hn
  obtain ⟨Z, P, adj, level⟩ := uniform n hn
  refine ⟨Z, ?_⟩
  intro u hu
  obtain ⟨k, hk, nf, cyc, Y, y, ft, qc, sep, gt, weil, fine⟩ := level u hu
  let : Field k := hk
  let : NumberField k := nf
  refine ⟨k, hk, nf, cyc, Y, y, ft, qc, sep, gt, weil, ?_⟩
  intro K _ _ B h F hF
  obtain ⟨ζ, eζ, hζ⟩ := lift_weilRoot (P K B h).embedding (3 ^ u) (by positivity)
  obtain ⟨hw, classify⟩ := fine K B h ζ eζ
  have hm : 0 < (Z K B h).X.dim := by
    rw [(Z K B h).product.ambient, h]
    omega
  have high : 1 < 3 ^ u := by omega
  exact ⟨(P K B h).levelSources F (adj K B h) (jz K _ F hF) hm high hζ hw,
    (P K B h).marked_points (adj K B h) (jz K _ F hF) hm high hζ hw (classify F hF)⟩

end Q473.PolarBridge
end
