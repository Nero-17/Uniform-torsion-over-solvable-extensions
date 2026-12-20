import Legendre473BaseEval
import Legendre473BasePoint

noncomputable section
namespace Q473.Legendre473
open MvPolynomial

variable {K L : Type} [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L]

theorem finiteChart_relation (f : Chart false →ₐ[ℚ] K) :
    f (y false) ^ 2 = f (x false) ^ 3 - 4 * f (x false) ^ 2 + 3 * f (x false) := by
  have h := congrArg f (chart_equation false)
  simp [equation, sub_eq_zero, map_ofNat] at h
  unfold x y
  rw [h]
  ring

theorem finitePoint_relation (p : FinitePoint K) :
    aeval ![p.val.1, p.val.2] (equation false) = 0 := by
  simp [equation, p.property]
  ring

def finiteEquiv (K : Type) [Field K] [Algebra ℚ K] :
    (Chart false →ₐ[ℚ] K) ≃ FinitePoint K where
  toFun f := ⟨(f (x false), f (y false)), finiteChart_relation f⟩
  invFun p := chartEval false p.val.1 p.val.2 (finitePoint_relation p)
  left_inv f := by
    apply chart_ext
    · exact chartEval_x false _ _ _
    · exact chartEval_y false _ _ _
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext (chartEval_x false _ _ (finitePoint_relation p))
      (chartEval_y false _ _ (finitePoint_relation p))

def finiteMap (φ : K →ₐ[ℚ] L) (p : FinitePoint K) : FinitePoint L :=
  ⟨(φ p.val.1, φ p.val.2), by
    simpa only [map_pow, map_sub, map_add, map_mul, map_ofNat] using congrArg φ p.property⟩

theorem finiteEquiv_natural (φ : K →ₐ[ℚ] L) (f : Chart false →ₐ[ℚ] K) :
    finiteEquiv L (φ.comp f) = finiteMap φ (finiteEquiv K f) := rfl

end Q473.Legendre473
