import Legendre473TwoTorsionLocal
import Legendre473BaseEquiv

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry

variable {R K : Type} [CommRing R] [Algebra ℚ R] [Field K] [Algebra ℚ K]
    (a b c d : R) (hc : c^2 = a*(a-1)*(a-3)) (hd : d^2 = b*(b-1)*(b-3))
    (u : twoTorsionLocal a b c d →ₐ[ℚ] K)

def twoTorsionParamImage : twoTorsionLocal a b c d :=
  algebraMap (inverseSlopeRing a b) (twoTorsionLocal a b c d) (inverseSlopeParam a b c d)

theorem twoTorsionParamImage_zero
    (h : u (algebraMap (inverseSlopeRing a b) (twoTorsionLocal a b c d)
       (algebraMap R (inverseSlopeRing a b) (d+c))) = 0) :
    u (twoTorsionParamImage a b c d) = 0 := by
  unfold twoTorsionParamImage inverseSlopeParam
  rw [map_mul, map_mul, h, zero_mul]

theorem twoTorsionLocalEval_x :
    twoTorsionLocalEval a b c d hc hd (x true) =
    twoTorsionParamImage a b c d ^ 2 *
      IsLocalization.Away.invSelf (S := twoTorsionLocal a b c d) (twoTorsionNorm a b c d) := by
  unfold twoTorsionLocalEval twoTorsionRecipEval
  exact chartEval_x _ _ _ _

theorem twoTorsionLocalEval_infinity
    (ht : u (twoTorsionParamImage a b c d) = 0) :
    u.comp (twoTorsionLocalEval a b c d hc hd) = infinityEval K := by
  apply infinityEval_unique
  rw [AlgHom.comp_apply, twoTorsionLocalEval_x, map_mul, map_pow, ht]
  simp

theorem twoTorsionLocalMorphism_none
    (h : u (algebraMap (inverseSlopeRing a b) (twoTorsionLocal a b c d)
       (algebraMap R (inverseSlopeRing a b) (d+c))) = 0) :
    Spec.map (CommRingCat.ofHom u.toRingHom) ≫ twoTorsionLocalMorphism a b c d hc hd =
      (fieldPoint (none : Option (FinitePoint K))).left := by
  rw [twoTorsionLocalMorphism, ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (u.comp (twoTorsionLocalEval a b c d hc hd)).toRingHom) ≫
    legendreInr = _
  rw [twoTorsionLocalEval_infinity a b c d hc hd u (twoTorsionParamImage_zero a b c d u h)]
  rfl

end Q473.Legendre473
