import Legendre473Input2371
import ExactJoinTerminal19GreenbergCatalog
import ExactJoinTerminal19GreenbergMaximum

open Q473Plus.Exact Q473Plus.Exact.Words
noncomputable section
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473.Division Q473.GroupTheory Q473.Rank
open Q473.Polar Coleman Matrix Q473.Legendre473 CategoryTheory
local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩

open Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model

theorem legendre473_catalog_log_points {g d : ℕ} (hg : 0 < g) (hd : 0 < d)
    (analytic : GeometricUniformisation) (A : AbelianVariety ℚ)
    (i : fieldTarget ≅ A.obj)
    (hzero : pointIdentification A i none = 0)
    (hneg : ∀ p, pointIdentification A i (some (FinitePoint.flip p)) =
      -pointIdentification A i (some p))
    (ι : AlgebraicClosure ℚ →+* ℂ)
    (singularModulus : legendre473_complexEnd A ι →
      IsIntegral ℤ (algebraMap ℚ ℂ terminal19Curve.j))
    (levi : LeviReference) (white : WhiteheadReference)
    (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ a b, ∀ j : ProductEntry a b, ∃ k ≤ rank a b,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ tables a b k)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (ref : ∀ p : ℕ, [Fact p.Prime] → FreeLieReferences p) :
    ∃ m : Member g d, ∀ h : ℕ,
      Finite ↥(m.variety.fieldTorsion (solvableLayer m.K h)) ∧
      2 * g * 2 ^ h ≤ Nat.log 2 (Nat.card ↥(m.variety.fieldTorsion (solvableLayer m.K h))) ∧
      ∃ j : Member g d,
        2 * g * 2 ^ h ≤ Nat.log 2 (Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h))) ∧
        ∀ k : Member g d, Nat.card ↥(k.variety.fieldTorsion (solvableLayer k.K h)) ≤
          Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h)) := by
  obtain ⟨m, hm⟩ := legendre473_lower_counted_points
    hg hd analytic A i hzero hneg ι singularModulus
  refine ⟨m, ?_⟩
  intro h
  have upper := fun k : Member g d =>
    (terminal19_greenberg_catalog_torsion levi white analytic ss poincare quotients
      rank tables coverage estimate ref k).2 h
  letI := (upper m).1
  obtain ⟨f⟩ := hm h
  have le : 2 ^ (2 * g * 2 ^ h) ≤ Nat.card ↥(m.variety.fieldTorsion (solvableLayer m.K h)) := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f f.injective
  obtain ⟨j, hj, _, hmax⟩ := terminal19_greenberg_exists_max
    (fun k : Member g d => Nat.card ↥(k.variety.fieldTorsion (solvableLayer k.K h)))
    m _ _ le (fun k => (upper k).2.1)
  exact ⟨(upper m).1, Nat.le_log_of_pow_le (by decide) le,
    j, Nat.le_log_of_pow_le (by decide) hj, hmax⟩

end Q473Plus.Effect.RankTables
