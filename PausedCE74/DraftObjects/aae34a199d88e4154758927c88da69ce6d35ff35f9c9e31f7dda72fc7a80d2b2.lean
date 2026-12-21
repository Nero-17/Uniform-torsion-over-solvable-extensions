import ExactJoinFirst19Complete

namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height Exact Q473.PrimeBridge

/-- The core rank is attained among stable subspaces with solvable residual image. -/
theorem actual_core_rank_residual_max {g d : ℕ} (analytic : GeometricUniformisation)
    (p : ℕ) [Fact p.Prime] (i : Member g d) :
    let H := actualImage analytic p i
    IsGreatest {n : ℕ | ∃ W, ∃ hw : stableUnder (rationalAction H) ⊤ W,
      Group.IsSolvable (residualImage H W hw) ∧ Module.finrank ℚ_[p] W = n}
      (Module.finrank ℚ_[p] (coreSpace H)) := by
  obtain ⟨_, greatest, criterion⟩ := actual_greatest analytic p i
  constructor
  · obtain ⟨W, hw, hs, he⟩ := greatest.1
    exact ⟨W, hw, (criterion W hw).mp hs, he⟩
  · rintro n ⟨W, hw, hs, he⟩
    exact greatest.2 ⟨W, hw, (criterion W hw).mpr hs, he⟩

end Q473Plus
