import Legendre473SumReciprocalGlue
import Legendre473ReciprocalIdentity
import Legendre473BaseEquiv

noncomputable section
namespace Q473.Legendre473.SumOverlap
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 1200000

def left : Chart false →ₐ[ℚ] sumPairOpen :=
  (IsScalarTower.toAlgHom ℚ sumPairRing sumPairOpen).comp sumPairLeft
def right : Chart false →ₐ[ℚ] sumPairOpen :=
  (IsScalarTower.toAlgHom ℚ sumPairRing sumPairOpen).comp sumPairRight
def denominatorInv : sumPairOpen := IsLocalization.Away.invSelf sumPairDen

theorem den_eq : (left (y false)+right (y false))*denominatorInv = 1 := by
  unfold left right
  rw [AlgHom.comp_apply, AlgHom.comp_apply, ← map_add]
  exact IsLocalization.Away.mul_invSelf (S := sumPairOpen) sumPairDen

variable {R : Type} [CommRing R] [Algebra ℚ R] (f : sumPairOpen →ₐ[ℚ] R)
def a := f (left (x false))
def b := f (right (x false))
def c := f (left (y false))
def d := f (right (y false))
def t (k : R) := (c f + d f)*k

theorem sum_x : (f.comp sumPairEval) (x false) =
    (cubicDifference (a f) (b f)*f denominatorInv)^2+4-a f-b f := by
  rw [AlgHom.comp_apply]
  unfold sumPairEval
  simp only [finiteEval_x, a, b, left, right, denominatorInv, cubicDifference,
    map_pow, map_add, map_mul, map_sub, map_ofNat]

theorem sum_y : (f.comp sumPairEval) (y false) =
    (cubicDifference (a f) (b f)*f denominatorInv)*
      (a f-(f.comp sumPairEval) (x false))-c f := by
  rw [sum_x, AlgHom.comp_apply]
  unfold sumPairEval
  simp only [finiteEval_y, a, b, c, left, right, denominatorInv, cubicDifference,
    map_pow, map_add, map_mul, map_sub, map_ofNat]

variable (k e : R) (hk : cubicDifference (a f) (b f)*k = 1)
    (he : (1+(4-a f-b f)*(t f k)^2)*e = 1)

include hk he in
theorem reciprocal_valid :
    (t f k*(a f*(t f k)^2-(1+(4-a f-b f)*(t f k)^2)-c f*(t f k)^3)*e^2)^2 =
      ((t f k)^2*e)*(1-(t f k)^2*e)*(1-3*((t f k)^2*e)) := by
  have hc : c f ^ 2 = a f*(a f-1)*(a f-3) := finite_relation (f.comp left)
  have hd : d f ^ 2 = b f*(b f-1)*(b f-3) := finite_relation (f.comp right)
  have hs : t f k*(d f-c f) = b f-a f := by
    have h : (c f+d f)*(d f-c f) = (b f-a f)*cubicDifference (a f) (b f) := by
      unfold cubicDifference
      linear_combination hd - hc
    unfold t
    rw [mul_right_comm, h, mul_assoc, hk, mul_one]
  have ht : t f k*cubicDifference (a f) (b f) = c f+d f := by
    unfold t
    rw [mul_assoc, mul_comm k, hk, mul_one]
  exact reciprocal_chart_equation _ _ _ _ _ _ hc hs ht he

def reciprocal (hk : cubicDifference (a f) (b f)*k = 1)
    (he : (1+(4-a f-b f)*(t f k)^2)*e = 1) : Chart true →ₐ[ℚ] R :=
  chartEval true ((t f k)^2*e)
    (t f k*(a f*(t f k)^2-(1+(4-a f-b f)*(t f k)^2)-c f*(t f k)^3)*e^2)
    (by simpa [equation] using sub_eq_zero.mpr (reciprocal_valid f k e hk he))

theorem actual_sum_reciprocal :
    Spec.map (CommRingCat.ofHom (f.comp sumPairEval).toRingHom) ≫ legendreInl =
      Spec.map (CommRingCat.ofHom (reciprocal f k e hk he).toRingHom) ≫ legendreInr := by
  have hj : (c f+d f)*f denominatorInv = 1 := by
    simpa only [c, d, map_add, map_mul, map_one] using congrArg f den_eq
  refine sum_reciprocal_morphism _ _ (a f) (b f) (c f) (d f) _ k e hj hk he
    (sum_x f) (sum_y f) ?_ ?_
  · unfold reciprocal
    exact chartEval_x _ _ _ _
  · unfold reciprocal
    exact chartEval_y _ _ _ _

section
variable {K : Type} [Field K] [Algebra ℚ K] (g : sumPairOpen →ₐ[ℚ] K)
    (l v : K) (hl : cubicDifference (a g) (b g)*l = 1)
    (hv : (1+(4-a g-b g)*(t g l)^2)*v = 1)

theorem actual_sum_field :
    fieldChart (g.comp sumPairEval) = fieldChart (reciprocal g l v hl hv) := by
  apply Over.OverMorphism.ext
  exact actual_sum_reciprocal g l v hl hv

theorem actual_sum_plus (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget) :
    (prod.lift (fieldChart (g.comp left)) (fieldChart (g.comp right)) ≫ plus =
      fieldChart (g.comp sumPairEval)) ↔
    (prod.lift (fieldChart (g.comp left)) (fieldChart (g.comp right)) ≫ plus =
      fieldChart (reciprocal g l v hl hv)) := by
  rw [actual_sum_field g l v hl hv]
end
end Q473.Legendre473.SumOverlap
