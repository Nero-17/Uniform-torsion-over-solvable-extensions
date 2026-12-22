import Q473Plus.MarkedPullback
import Q473Plus.SectionPB
import Q473Plus.PointSection
open AlgebraicGeometry CategoryTheory Q473.Variety
namespace Q473Plus
variable {G R E : Type} [Group G] [CommRing R] [Algebra ℚ R] [Field E] [NumberField E]
    {σ : G →* (R ≃ₐ[ℚ] R)} {value : invariantAlgebra σ →ₐ[ℚ] E}
    {B : AbelianVariety E} {D : SchemeFamily σ value B}
variable {K : Type} [Field K] [NumberField K] [Algebra E K]
    {y : R →ₐ[ℚ] (AlgebraicClosure K)} {A : AbelianVariety K}
noncomputable def MarkedPullback.equiv (M : MarkedPullback D y A)
    (compat : ∀ r : invariantAlgebra σ, algebraMap K (AlgebraicClosure K)
      (algebraMap E K (value r)) = y r.val) :
    A.Points ≃ {z : (D.model K).Upper // z.val ≫ D.p = specPointEquiv _ _ y} :=
  (pointSection A).trans ((sectionPB M.left M.t _ _ M.sourceSquare).symm.trans
    ((sectionPB M.right M.t _ _ M.targetSquare).trans (D.includeFibre y compat)))
end Q473Plus
