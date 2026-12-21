import Legendre473DiagonalTangent
import Legendre473DiagonalPoint

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry Q473Plus.Lie
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem diagonal_spec_eval (f : TangentRing →ₐ[ℚ] K) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ diagonalTangentMorphism =
      Spec.map (CommRingCat.ofHom (f.comp tangentEval).toRingHom) ≫ legendreInl := by
  unfold diagonalTangentMorphism
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

def diagonalChartPoint (p : Chart false →ₐ[ℚ] K) : FinitePoint K :=
  ⟨(p (x false), p (y false)), (finitePoint_iff _ _).mp (finiteEval_nonsingular p)⟩

theorem diagonal_spec_add (f : TangentRing →ₐ[ℚ] K) :
    finiteEvalPoint (f.comp tangentEval) =
      finiteEvalPoint (f.comp tangentChartMap) + finiteEvalPoint (f.comp tangentChartMap) := by
  let p := diagonalChartPoint (f.comp tangentChartMap)
  have hc : p.val.2 ≠ 0 := by
    have hi := congrArg f (IsLocalization.Away.mul_invSelf (S := TangentRing) (2 * y false))
    change f (tangentChartMap (2 * y false) * _) = f 1 at hi
    rw [map_mul, map_mul, map_ofNat, map_mul, map_ofNat, map_one] at hi
    change f (tangentChartMap (y false)) ≠ 0
    intro h
    rw [h, mul_zero, zero_mul] at hi
    exact zero_ne_one hi
  have hm : (p.val.2 + p.val.2) * f tangentSlope = cubicDifference p.val.1 p.val.1 := by
    rw [← two_mul, cubicDifference_diag]
    simpa only [p, diagonalChartPoint, AlgHom.comp_apply, map_mul, map_add,
      map_sub, map_pow, map_ofNat] using congrArg f tangentSlope_eq
  obtain ⟨q, hx, hy, he⟩ := diagonal_point_add p hc _ hm
  have hq : diagonalChartPoint (f.comp tangentEval) = q := by
    apply Subtype.ext
    apply Prod.ext
    · rw [hx]
      simp only [diagonalChartPoint, AlgHom.comp_apply, tangentEval, finiteEval_x,
        map_pow, map_add, map_sub, map_mul, map_ofNat, p]
    · rw [hy, hx]
      simp only [diagonalChartPoint, AlgHom.comp_apply, tangentEval, finiteEval_y,
        map_pow, map_add, map_sub, map_mul, map_ofNat, p]
  rw [← hq] at he
  exact he.symm

end Q473.Legendre473
