import Q473Plus.ActualCoreSpectrum
import Q473Plus.Exact.ProsolvableSpace

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety Exact
variable {p g d : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1200000
theorem actual_greatest (analytic : GeometricUniformisation) (p : ℕ) [Fact p.Prime]
    (i : Member g d) :
    let H := actualImage analytic p i
    IsGreatest {W | stableUnder (rationalAction H) ⊤ W ∧ prosolvableOn H W} (coreSpace H) ∧
    IsGreatest {n : ℕ | ∃ W, stableUnder (rationalAction H) ⊤ W ∧ prosolvableOn H W ∧
      Module.finrank ℚ_[p] W = n} (Module.finrank ℚ_[p] (coreSpace H)) ∧
    ∀ W (hw : stableUnder (rationalAction H) ⊤ W),
      prosolvableOn H W ↔ Group.IsSolvable (residualImage H W hw) := by
  let H := actualImage analytic p i
  let _ : CompactSpace H := compact_actual analytic p i
  have h := largest_prosolvable H
  refine ⟨h,⟨⟨coreSpace H,h.1.1,h.1.2,rfl⟩,?_⟩,?_⟩
  · rintro n ⟨W,hw,hs,rfl⟩
    exact Submodule.finrank_mono (h.2 (show stableUnder (rationalAction H) ⊤ W ∧
      prosolvableOn H W from ⟨hw,hs⟩))
  · intro W hw
    rw [prosolvable_iff H W hw, ← constituent_solvable H W hw]
    exact ⟨fun sub a ha x hx => sub hx a ha, fun fix x hx a ha => fix a ha x hx⟩

end Q473Plus
