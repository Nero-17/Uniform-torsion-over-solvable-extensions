import D10ThreeQuotient
import TateGeo6

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Effect.RankTables Q473Plus.Cad.LevelThree

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (h : GeometricUniformisation)

theorem e10_three_equivariant (σ : Field.absoluteGaloisGroup K)
    (x : geometricTate A 3) :
    letI := threeModule ↥(primary 3 A.Points)
    d10ThreeQuotient A h (Quotient.mk _ (primaryThreeIntRep A σ x)) =
      threeStandardEquiv A h (geometricThreeRep A σ
        ((threeStandardEquiv A h).symm (d10ThreeQuotient A h (Quotient.mk _ x)))) := by
  letI := threeModule ↥(primary 3 A.Points)
  rw [d10ThreeQuotient_apply, d10ThreeQuotient_apply, AddEquiv.symm_apply_apply]
  apply congrArg (threeStandardEquiv A h)
  exact Subtype.ext (geometricThreeRep_first A σ x)

include h in
theorem e10_three_kernel (σ : Field.absoluteGaloisGroup K) :
    letI := threeModule ↥(primary 3 A.Points)
    (∀ t, geometricThreeRep A σ t = t) ↔
      ∀ x : geometricTate A 3, ∃ y : geometricTate A 3,
        primaryThreeIntRep A σ x - x = (3 : ℕ) • y := by
  letI := threeModule ↥(primary 3 A.Points)
  constructor
  · intro fixed x
    apply (d10ThreeCoordinates_eq A h (primaryThreeIntRep A σ x) x).mp
    rw [← d10ThreeQuotient_apply, e10_three_equivariant A h σ x, fixed,
      AddEquiv.apply_symm_apply, d10ThreeQuotient_apply]
  · intro congr t
    obtain ⟨x, hx⟩ := geoTowerThreeSurj A h t
    have he := (d10ThreeCoordinates_eq A h (primaryThreeIntRep A σ x) x).mpr (congr x)
    have eq := (threeStandardEquiv A h).injective he
    have act : reduceTowerThree ℤ_[3] (primary 3 A.Points) (primaryThreeIntRep A σ x) =
        geometricThreeRep A σ (reduceTowerThree ℤ_[3] (primary 3 A.Points) x) :=
      Subtype.ext (geometricThreeRep_first A σ x)
    rw [← hx]
    exact act.symm.trans eq

end Q473Plus.Cad.Fiber7


