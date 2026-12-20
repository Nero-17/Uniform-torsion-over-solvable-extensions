import IRigidGeometry
import IRigidPrimary
import IRigidQuot
import ITateModule

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (analytic : GeometricUniformisation) (p : ℕ) [Fact p.Prime] (n : ℕ)

noncomputable def geometricQuot473 (h : GeometricUniformisation) :
    (tower ℤ_[p] p ↥(primary p A.Points) ⧸
      (levelProjection (M := ↥(primary p A.Points)) ℤ_[p] p n).ker) ≃+
    ↥(division A.Points (p ^ n)) :=
  (levelQuotEquiv ℤ_[p] (primary_surj
    (points_mul_surjective473 A h (Fact.out : p.Prime).pos)) n).trans
    (primaryDivisionEquiv p n A.Points)

theorem geometricQuot473_apply (x : tower ℤ_[p] p ↥(primary p A.Points)) :
    (geometricQuot473 A p n analytic (QuotientAddGroup.mk x)).val =
      (x.val n).val := rfl

end Q473Plus.Effect.RankTables
