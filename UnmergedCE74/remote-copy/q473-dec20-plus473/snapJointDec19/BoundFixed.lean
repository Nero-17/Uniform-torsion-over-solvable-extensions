import ExactJoinTerminal19PowerPoints

namespace Q473Plus.Lie
open Q473.Variety Q473.DepthBridge Q473.Main Q473.Fields Q473.ModelBridge

theorem terminal53_power_fixed_embedding {K : Type} [Field K] [NumberField K]
    (analytic : GeometricUniformisation) (A : AbelianVariety K) (dim : A.dim = 1)
    {g : ℕ} (P : FinitePower A g)
    (base : ∀ σ : Gal K, ∀ z : A.Points, (2 : ℕ) • z = 0 → σ • z = z)
    (h : ℕ) :
    division P.variety.Points (2 ^ (2 ^ h)) ≤ torsionOver P.variety (solvableLayer K h) ∧
    Nonempty ((Fin g → Fin 2 → ZMod (2 ^ (2 ^ h))) ↪
      ↥(P.variety.fieldTorsion (solvableLayer K h))) :=
  ⟨terminal19_division_fixed P.variety (terminal19_power_two P base) h,
    terminal19_power_embedding analytic A dim P base h⟩

end Q473Plus.Lie
