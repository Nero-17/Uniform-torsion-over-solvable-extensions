import Legendre473DiagonalSpecPoint

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry
open scoped Classical

def sumDiagIn := IsScalarTower.toAlgHom ℚ sumPairRing sumPairOpen

variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem sum_diagonal_eval (f : sumPairOpen →ₐ[ℚ] K) (g : TangentRing →ₐ[ℚ] K)
    (hl : ∀ t, f (sumDiagIn (sumPairLeft t)) = g (tangentChartMap t))
    (hr : ∀ t, f (sumDiagIn (sumPairRight t)) = g (tangentChartMap t)) :
    f.comp sumPairEval = g.comp tangentEval := by
  let j := IsLocalization.Away.invSelf (S := sumPairOpen) sumPairDen
  let k := IsLocalization.Away.invSelf (S := TangentRing) (2 * y false)
  have hj : (2 * g (tangentChartMap (y false))) * f j = 1 := by
    have h : sumDiagIn sumPairDen * j = 1 :=
      IsLocalization.Away.mul_invSelf (S := sumPairOpen) sumPairDen
    change sumDiagIn (sumPairLeft (y false) + sumPairRight (y false)) * j = 1 at h
    rw [map_add] at h
    simpa only [map_mul, map_add, hl, hr, map_one, two_mul] using congrArg f h
  have hk : (2 * g (tangentChartMap (y false))) * g k = 1 := by
    have h : tangentChartMap (2 * y false) * k = 1 :=
      IsLocalization.Away.mul_invSelf (S := TangentRing) (2 * y false)
    simpa only [map_mul, map_ofNat, map_one] using congrArg g h
  have hi : f j = g k := by
    calc
      f j = f j * (2 * g (tangentChartMap (y false)) * g k) := by rw [hk, mul_one]
      _ = g k := by rw [← mul_assoc, mul_comm (f j), hj, one_mul]
  have hs : f (cubicDifference (sumDiagIn (sumPairLeft (x false)))
      (sumDiagIn (sumPairRight (x false))) * j) = g tangentSlope := by
    unfold tangentSlope
    change _ = g ((3 * tangentChartMap (x false) ^ 2 - 8 * tangentChartMap (x false) + 3) * k)
    simp only [cubicDifference, map_mul, map_add, map_sub, map_pow, map_ofNat, hl, hr, hi]
    ring
  have hx : (f.comp sumPairEval) (x false) = (g.comp tangentEval) (x false) := by
    simp only [AlgHom.comp_apply, sumPairEval, tangentEval, finiteEval_x]
    change f ((cubicDifference (sumDiagIn (sumPairLeft (x false)))
      (sumDiagIn (sumPairRight (x false))) * j)^2 + 4 -
      sumDiagIn (sumPairLeft (x false)) - sumDiagIn (sumPairRight (x false))) = _
    rw [map_sub, map_sub, map_add, map_pow, hs, hl, hr]
    simp only [map_sub, map_add, map_mul, map_ofNat, map_pow]
    ring
  have hy : (f.comp sumPairEval) (y false) = (g.comp tangentEval) (y false) := by
    change f (sumPairEval (y false)) = g (tangentEval (y false))
    have hy₁ : sumPairEval (y false) =
        cubicDifference (sumDiagIn (sumPairLeft (x false)))
          (sumDiagIn (sumPairRight (x false))) * j *
          (sumDiagIn (sumPairLeft (x false)) - sumPairEval (x false)) -
          sumDiagIn (sumPairLeft (y false)) := by
      simp only [sumPairEval, finiteEval_x, finiteEval_y, sumDiagIn, AlgHom.comp_apply, j]
    have hy₂ : tangentEval (y false) = tangentSlope *
        (tangentChartMap (x false) - tangentEval (x false)) - tangentChartMap (y false) := by
      simp only [tangentEval, finiteEval_x, finiteEval_y]
    change f (sumPairEval (x false)) = g (tangentEval (x false)) at hx
    rw [hy₁, hy₂, map_sub, map_mul, hs, map_sub, hl, hx, hl, map_sub, map_mul, map_sub]
  let p := g.comp tangentEval
  have he : MvPolynomial.aeval ![p (x false), p (y false)] (equation false) = 0 := by
    simp [equation, map_ofNat, finite_relation p]
  exact (chartEval_unique false _ _ he _ hx hy).trans
    (chartEval_unique false _ _ he p rfl rfl).symm

theorem sum_diagonal_spec_point (f : sumPairOpen →ₐ[ℚ] K) (g : TangentRing →ₐ[ℚ] K)
    (hl : ∀ t, f (sumDiagIn (sumPairLeft t)) = g (tangentChartMap t))
    (hr : ∀ t, f (sumDiagIn (sumPairRight t)) = g (tangentChartMap t)) :
    (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ sumPairOpenMorphism =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ diagonalTangentMorphism) ∧
    finiteEvalPoint (f.comp sumPairEval) =
      finiteEvalPoint (g.comp tangentChartMap) + finiteEvalPoint (g.comp tangentChartMap) := by
  have he := sum_diagonal_eval f g hl hr
  constructor
  · rw [diagonal_spec_eval, ← he]
    unfold sumPairOpenMorphism
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  · rw [he]
    exact diagonal_spec_add g

end Q473.Legendre473

