import Legendre473ActualGalLower

noncomputable section
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473.Division Q473.GroupTheory Q473.Rank
open Q473.Polar Coleman Matrix Q473.Legendre473 CategoryTheory
local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩

theorem legendre473_lower_counted_points {g d : ℕ} (hg : 0 < g) (hd : 0 < d)
    (analytic : GeometricUniformisation) (A : AbelianVariety ℚ)
    (i : fieldTarget ≅ A.obj)
    (hzero : pointIdentification A i none = 0)
    (hneg : ∀ p, pointIdentification A i (some (FinitePoint.flip p)) =
      -pointIdentification A i (some p))
    (ι : AlgebraicClosure ℚ →+* ℂ)
    (singularModulus : legendre473_complexEnd A ι →
      IsIntegral ℤ (algebraMap ℚ ℂ terminal19Curve.j)) :
    ∃ m : Member g d, ∀ h : ℕ,
      Nonempty (Fin (2 ^ (2 * g * 2 ^ h)) ↪
        ↥(m.variety.fieldTorsion (solvableLayer m.K h))) := by
  obtain ⟨m, hm⟩ := legendre473_lower_actual_points
    hg hd analytic A i hzero hneg ι singularModulus
  refine ⟨m, ?_⟩
  intro h
  obtain ⟨f⟩ := hm h
  have hc : Fintype.card (Fin g → Fin 2 → ZMod (2 ^ (2 ^ h))) =
      2 ^ (2 * g * 2 ^ h) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ZMod.card, ← pow_mul, ← pow_mul]
    congr 1
    ring
  exact ⟨(Fintype.equivFinOfCardEq hc).symm.toEmbedding.trans f⟩

end Q473Plus.Effect.RankTables
