import Q473.Main.Torus
import Q473.CountBridge.HighLevel
import Q473.CountBridge.PointPiece
import Q473.CountBridge.PowerDescent
import Q473.PolarBridge.ActualPresentation
import Q473.DepthBridge.Individual
import Q473.Variety.Continuous

noncomputable section
namespace Q473.Main
open AlgebraicGeometry CategoryTheory
open Q473.Variety Q473.Division Q473.PolarBridge Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge Q473.CountBridge Q473.Height

/-- Fix the moduli space before any degree or field is supplied. -/
def LevelGeometry : Prop :=
  ∀ n u : ℕ, 0 < n → 12 * (4 * (8 * n)) < 3 ^ u →
    ∃ (k : Type) (_ : Field k) (_ : NumberField k)
      (_ : IsCyclotomicExtension {3 ^ u} ℚ k)
      (Y : Scheme.{0}) (y : Y ⟶ ptSpec k),
      LocallyOfFiniteType y ∧ QuasiCompact y ∧ IsSeparated y ∧
      GeometricGeneralType y ∧ WeilModels y ∧
      ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K), A.dim = n →
        ∀ (F : IntermediateField K (AlgebraicClosure K)),
          FiniteDimensional K F → Nonempty (ZarhinData y n u A F ↥F)

theorem fixedModuli_of_level_geometry
    (level : LevelGeometry) (add : GeneralTypeAddition)
    (piece : ∀ (k : Type) [Field k] [NumberField k], PointPieceInput k)
    (power : ∀ (k : Type) [Field k] [NumberField k], AbramovichInput k)
    (spread : ∀ (k : Type) [Field k] [NumberField k], SpreadInput k) :
    FixedModuli := by
  intro n D hn
  obtain ⟨u, hu⟩ := common_level n
  obtain ⟨k, hk, hnf, cycl, Y, y, ft, qc, sep, gt, weil, data⟩ := level n u hn hu
  let : Field k := hk
  let : NumberField k := hnf
  let : IsCyclotomicExtension {3 ^ u} ℚ k := cycl
  let : LocallyOfFiniteType y := ft
  let : QuasiCompact y := qc
  let : IsSeparated y := sep
  refine ⟨k, hk, hnf, Y, y, u, generalTypeTest,
    controlledModels_of_geometricGeneralType gt add weil _, (piece k).splitting,
    fiberPowerInput_of_geometry (power k) (spread k), ?_⟩
  intro K _ _ A hdim F hF _
  obtain ⟨Z⟩ := data K A hdim F hF
  exact Z.presentation

end Q473.Main
