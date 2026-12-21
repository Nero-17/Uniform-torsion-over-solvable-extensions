import TateGeo42
import TateGeo22

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473Plus.Effect.RankTables

noncomputable def geo52Partner {g d : ℕ} (analytic : GeometricUniformisation)
    (p : ℕ) [Fact p.Prime] (i : Member g d) (B : AbelianVariety i.K)
    (pair : ↥(division i.variety.Points 3) →+ ↥(division B.Points 3) →+ ZMod 3)
    (left : Function.Injective pair) (right : Function.Injective pair.flip) :
    Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p] :=
  partnerTateRep22 analytic p i B
    (geo42PerfectDimension i.variety B analytic 3 (by decide) pair left right).2.symm

end Q473Plus
