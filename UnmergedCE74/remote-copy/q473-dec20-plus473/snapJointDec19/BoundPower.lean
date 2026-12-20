import ExactJoinTerminal19PowerCM

namespace Q473Plus.Lie
open Q473.Variety Q473.DepthBridge Q473.Main

noncomputable def boundPowerMember {g d : ℕ} (hd : 0 < d)
    {A : AbelianVariety ℚ} (dim : A.dim = 1) (cm : NoGeometricCMFactor A)
    (P : FinitePower A g) : Member g d where
  K := ℚ
  variety := P.variety
  dimension := by rw [P.dim, dim, mul_one]
  degree := by rw [Module.finrank_self]; exact hd
  nonCM := terminal19_power_nonCM P cm

end Q473Plus.Lie
