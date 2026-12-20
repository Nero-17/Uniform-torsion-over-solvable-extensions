import ExactJoinTerminal19PowerPoints

namespace Q473Plus.Lie
open Q473.Variety Q473.DepthBridge Q473.Main Q473.Fields Q473.ModelBridge

theorem terminal19_power_card_lower {K : Type} [Field K] [NumberField K]
    (analytic : GeometricUniformisation) (A : AbelianVariety K) (dim : A.dim = 1)
    {g : ℕ} (P : FinitePower A g)
    (base : ∀ σ : Gal K, ∀ z : A.Points, (2 : ℕ) • z = 0 → σ • z = z)
    (h : ℕ) [Finite ↥(P.variety.fieldTorsion (solvableLayer K h))] :
    2 ^ (2 * g * 2 ^ h) ≤ Nat.card ↥(P.variety.fieldTorsion (solvableLayer K h)) := by
  obtain ⟨f⟩ := terminal19_power_embedding analytic A dim P base h
  refine le_trans (le_of_eq ?_) (Nat.card_le_card_of_injective f f.injective)
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, ZMod.card, ← pow_mul, ← pow_mul]
  congr 1
  ring

end Q473Plus.Lie
