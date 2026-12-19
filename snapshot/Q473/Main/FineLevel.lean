import Q473.CountBridge.SchemeHeightWeakLang
import Q473.CountBridge.DominantModel
import Q473.Main.LevelGeometry
import Q473.PolarBridge.StandardGeometry
import Q473.CountBridge.IntegralOpen
import Q473.CountBridge.HomogeneousModels

noncomputable section
namespace Q473.Main
open AlgebraicGeometry CategoryTheory
open Q473.Variety Q473.PolarBridge Q473.CountBridge Q473.Height

/-- A choice over the original number field precedes all choices of
level and field of definition. Fine classification only concerns the
polarization and torsion comparison actually chosen. -/
def FineLevelModels : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ Z : ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
      A.dim = n → PolarizedSources A,
    ∀ u : ℕ, 12 * (4 * (8 * n)) < 3 ^ u →
      ∃ (k : Type) (_ : Field k) (_ : NumberField k)
        (_ : IsCyclotomicExtension {3 ^ u} ℚ k)
        (Y : Scheme.{0}) (y : Y ⟶ ptSpec k),
        LocallyOfFiniteType y ∧ QuasiCompact y ∧ IsSeparated y ∧
        GeometricGeneralType y ∧ WeilModels y ∧
        ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (h : A.dim = n)
          (F : IntermediateField K (AlgebraicClosure K)), FiniteDimensional K F →
          ∃ S : LevelSources (Z K A h) F u, Nonempty (MarkedPoints y S)

theorem level_of_fine_models (fine : FineLevelModels) : LevelGeometry := by
  intro n u hn hu
  obtain ⟨Z, level⟩ := fine n hn
  obtain ⟨k, hk, nf, cyc, Y, y, ft, qc, sep, gt, weil, marked⟩ := level u hu
  let : Field k := hk
  let : NumberField k := nf
  exact ⟨k, hk, nf, cyc, Y, y, ft, qc, sep, gt, weil, by
    intro K _ _ A hd F hF
    obtain ⟨S, ⟨P⟩⟩ := marked K A hd F hF
    exact ⟨ZarhinData.of_sources (Z K A hd) S P hn hd hu⟩⟩

theorem fixed_moduli_from_projective_models
    (fine : FineLevelModels) (add : GeneralTypeAddition)
    (piece : ∀ (k : Type) [Field k] [NumberField k], IntegralOpenInput k)
    (power : ∀ (k : Type) [Field k] [NumberField k], AbramovichInput k)
    (spread : ∀ (k : Type) [Field k] [NumberField k], DominantSpreading k) :
    FixedModuliFor ProjectiveGeneralTypeTarget := by
  intro n D hn
  obtain ⟨u, hu⟩ := common_level n
  obtain ⟨k, hk, hnf, cycl, Y, y, ft, qc, sep, gt, weil, data⟩ :=
    level_of_fine_models fine n u hn hu
  let : Field k := hk
  let : NumberField k := hnf
  let : IsCyclotomicExtension {3 ^ u} ℚ k := cycl
  let : LocallyOfFiniteType y := ft
  let : QuasiCompact y := qc
  let : IsSeparated y := sep
  exact ⟨k, hk, hnf, Y, y, u, generalTypeTest,
    controlledModels_of_geometricGeneralType gt add weil _, (piece k).splitting,
    power_into_projective_general_type (power k) (spread k).geometric,
    fun K _ _ A ha F hf _ => (data K A ha F hf).elim (fun z => z.presentation)⟩

end Q473.Main
