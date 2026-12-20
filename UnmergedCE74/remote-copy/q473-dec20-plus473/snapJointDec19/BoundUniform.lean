import ExactJoinLie19EffectiveOutput
import Q473Plus.Lie.EffectiveOutput

namespace Q473Plus.Lie
open Q473.ModelBridge Q473.PrimeBridge Grid.Model Greenberg Q473.Main Q473.Fields Q473.Variety

variable (theory : ∀ r, Decomposition r)
    (C : ℕ → ℕ → ℕ) (D g d : ℕ)

theorem bound53_uniform_product (analytic : Q473.ModelBridge.GeometricUniformisation)
    (ps : Supported g d (primeCutoff C D g d))
    (localBound : ∀ h p, p.Prime → p ≤ primeCutoff C D g d →
      Primary g d p h (Grid.Model.greenbergPrimaryExponent theory C D g d h p))
    (i : Member g d) :
    ∀ h, Finite ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ∧
      Nat.card ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ≤
        ∏ p ∈ (Finset.range (primeCutoff C D g d + 1)).filter Nat.Prime,
          p ^ (2*g*Grid.Model.greenbergPrimaryExponent theory C D g d h p) := by
  intro h
  obtain ⟨fin, bound, _⟩ :=
    (greenberg_effective_output theory C D g d analytic ps localBound i).2 h
  exact ⟨fin, bound⟩

end Q473Plus.Lie
