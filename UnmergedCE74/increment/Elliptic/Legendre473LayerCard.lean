import Legendre473EndLower

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473.Division Q473.GroupTheory Q473.Rank
open Q473.Polar Coleman Matrix
local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩

theorem legendre473_layer_card_lower {g d : ℕ} (hg : 0 < g) (hd : 0 < d)
    (analytic : GeometricUniformisation) (A : AbelianVariety ℚ)
    (c : Terminal21Coordinates A) (ι : AlgebraicClosure ℚ →+* ℂ)
    (singularModulus : legendre473_complexEnd A ι →
      IsIntegral ℤ (algebraMap ℚ ℂ terminal19Curve.j)) :
    ∃ i : Member g d, ∀ h : ℕ,
      ∃ s : Finset ↥(i.variety.fieldTorsion (solvableLayer i.K h)),
        s.card = 2 ^ (2 * g * 2 ^ h) := by
  obtain ⟨i, hi⟩ := legendre473_lower_of_complex_end hg hd analytic A c ι singularModulus
  refine ⟨i, fun h => ?_⟩
  obtain ⟨e⟩ := hi h
  refine ⟨Finset.univ.map e, ?_⟩
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, ZMod.card, ← pow_mul, ← pow_mul]
  congr 1
  ring

end Q473Plus.Effect.RankTables
