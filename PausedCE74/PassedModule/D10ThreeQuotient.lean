import TateGeo1
import TateGeo3
import A04Independent

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Effect.RankTables Q473Plus.Cad.LevelThree

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (h : GeometricUniformisation)

noncomputable def d10ThreeQuotient :
    Quotient (A04Independent.tripleRelation (tower ℤ_[3] 3 (primary 3 A.Points))) ≃
      Standard A.dim :=
  (Equiv.ofBijective
    (A04Independent.tripleReduction (reduceTowerThree ℤ_[3] (primary 3 A.Points))
      (reduceTowerThree_kernel ℤ_[3] (primary 3 A.Points)))
    (A04Independent.tripleBijective _ (reduceTowerThree_kernel ℤ_[3] (primary 3 A.Points))
      (geoTowerThreeSurj A h))).trans (threeStandardEquiv A h).toEquiv

theorem d10ThreeQuotient_apply (x : tower ℤ_[3] 3 (primary 3 A.Points)) :
    d10ThreeQuotient A h (Quotient.mk _ x) =
      threeStandardEquiv A h (reduceTowerThree ℤ_[3] (primary 3 A.Points) x) := rfl

theorem d10ThreeCoordinates_eq (x y : tower ℤ_[3] 3 (primary 3 A.Points)) :
    threeStandardEquiv A h (reduceTowerThree ℤ_[3] (primary 3 A.Points) x) =
      threeStandardEquiv A h (reduceTowerThree ℤ_[3] (primary 3 A.Points) y) ↔
      ∃ z : tower ℤ_[3] 3 (primary 3 A.Points), x - y = (3 : ℕ) • z := by
  rw [(threeStandardEquiv A h).injective.eq_iff]
  exact A04Independent.tripleEq _ (reduceTowerThree_kernel ℤ_[3] (primary 3 A.Points)) x y

end Q473Plus.Cad.Fiber7
