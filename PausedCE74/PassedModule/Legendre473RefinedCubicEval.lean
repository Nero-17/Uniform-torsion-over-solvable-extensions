import Legendre473CubicSpecifiedOutput
import Legendre473RefinedTwoLifts

noncomputable section
namespace Q473.Legendre473.RefinedCubicEval
open CategoryTheory AlgebraicGeometry Q473Plus.Lie
open scoped Classical
local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩
set_option backward.isDefEq.respectTransparency false

abbrev Source := refinedSecondRing inversePairCubic sumPairDen
def firstMap := refinedFirstMap inversePairCubic
def secondMap := refinedSecondMap inversePairCubic sumPairDen
def base := secondMap.comp firstMap
def left := base.comp sumPairLeft
def right := base.comp sumPairRight
def denInv := secondMap (IsLocalization.Away.invSelf
  (S := refinedFirstRing inversePairCubic) inversePairCubic)
def normInv := IsLocalization.Away.invSelf (S := Source)
  (refinedNormalNum inversePairCubic sumPairDen)

private theorem mapProductOne473 {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (f : A →ₐ[ℚ] B) {d j : A} (h : d * j = 1) :
    f d * f j = 1 := by
  rw [← map_mul, h, map_one]

private theorem mapPolynomial473 {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (f : A →ₐ[ℚ] B) (d z u v : A) :
    f (refinedPolynomial473 d z u v) =
      (f d)^2 + (4 - f u - f v) * (f z)^2 := by
  simp only [refinedPolynomial473, map_add, map_mul, map_sub, map_pow, map_ofNat]

private theorem mapCubic473 {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (f : A →ₐ[ℚ] B) (u v : A) :
    f (cubicDifference u v) = cubicDifference (f u) (f v) := by
  simp only [cubicDifference, map_add, map_mul, map_sub, map_pow, map_ofNat]

private theorem mappedDen473 : base inversePairCubic = cubicDifference (left (x false)) (right (x false)) := by
  exact mapCubic473 base (sumPairLeft (x false)) (sumPairRight (x false))

private theorem mapPairSum473 {C A B : Type} [CommRing C] [CommRing A] [CommRing B]
    [Algebra ℚ C] [Algebra ℚ A] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (l r : C →ₐ[ℚ] A) (u : C) :
    f (l u + r u) = (f.comp l) u + (f.comp r) u :=
  map_add f (l u) (r u)

set_option maxHeartbeats 500000 in
private theorem mappedZ473 : base sumPairDen = left (y false) + right (y false) := by
  have h := mapPairSum473 (C := Chart false) (A := sumPairRing) (B := Source)
    base sumPairLeft sumPairRight (y false)
  exact h

theorem denEq : (cubicDifference (left (x false)) (right (x false)))*denInv = 1 := by
  have h : firstMap inversePairCubic * IsLocalization.Away.invSelf
      (S := refinedFirstRing inversePairCubic) inversePairCubic = 1 :=
    IsLocalization.Away.mul_invSelf (S := refinedFirstRing inversePairCubic) inversePairCubic
  rw [← mappedDen473]
  exact mapProductOne473 secondMap h

theorem normEq : inversePairA (left (x false)) (right (x false))
    ((left (y false)+right (y false))*denInv)*normInv = 1 := by
  have h : secondMap (refinedNormalNum inversePairCubic sumPairDen)*normInv = 1 :=
    IsLocalization.Away.mul_invSelf (S := Source)
      (refinedNormalNum inversePairCubic sumPairDen)
  have hnum : secondMap (refinedNormalNum inversePairCubic sumPairDen) =
      inversePairA (left (x false)) (right (x false))
        ((left (y false)+right (y false))*denInv) := by
    change secondMap (firstMap (refinedSecondFactor inversePairCubic sumPairDen) *
      (IsLocalization.Away.invSelf (S := refinedFirstRing inversePairCubic)
        inversePairCubic)^2) = _
    rw [map_mul,map_pow]
    change base (refinedSecondFactor inversePairCubic sumPairDen) * denInv^2 = _
    have hm := mapPolynomial473 base inversePairCubic sumPairDen
      (sumPairLeft (x false)) (sumPairRight (x false))
    rw [mappedDen473, mappedZ473] at hm
    unfold refinedSecondFactor
    rw [hm]
    change ((cubicDifference (left (x false)) (right (x false)))^2 +
      (4-left (x false)-right (x false))*(left (y false)+right (y false))^2) *
      denInv^2 = _
    unfold inversePairA
    rw [add_mul, ← mul_pow,denEq]
    ring
  rw [← hnum]
  exact h

variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]
    (g : Source →ₐ[ℚ] K)

theorem fieldDen : (cubicDifference ((g.comp left) (x false)) ((g.comp right) (x false)))*g denInv = 1 := by
  simpa only [AlgHom.comp_apply,cubicDifference,map_add,map_pow,map_ofNat,map_mul,map_sub,map_one] using congrArg g denEq

theorem fieldNorm : inversePairA ((g.comp left) (x false)) ((g.comp right) (x false))
    (((g.comp left) (y false)+(g.comp right) (y false))*g denInv)*g normInv = 1 := by
  simpa only [AlgHom.comp_apply,inversePairA,map_add,map_mul,map_sub,map_pow,
    map_one,map_ofNat] using congrArg g normEq

theorem refinedCubicEval (r : Chart true →ₐ[ℚ] Source)
    (hx : r (x true) = ((left (y false)+right (y false))*denInv)^2*normInv)
    (hy : r (y true) = inversePairC (left (x false)) (right (x false))
      (left (y false)) ((left (y false)+right (y false))*denInv)*normInv^2) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom r.toRingHom) ≫ legendreInr) =
      (fieldPoint ((pointEquiv K).symm
        (pointEquiv K (some (finiteEquiv K (g.comp left))) +
         pointEquiv K (some (finiteEquiv K (g.comp right)))))).left := by
  have hc := cubicOutputCoordinates g r (left (x false)) (right (x false))
    (left (y false)) (right (y false)) denInv normInv hx hy
  have h := cubicSpecifiedOutput (finiteEquiv K (g.comp left))
    (finiteEquiv K (g.comp right)) (g denInv) (g normInv)
    (fieldDen g) (fieldNorm g) (g.comp r) hc.1 hc.2
  have he := congrArg (pointEquiv K).symm h
  rw [Equiv.symm_apply_apply] at he
  have hv := congrArg (fieldPointEquiv K) he
  rw [Equiv.apply_symm_apply] at hv
  rw [← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun z : fieldSource K ⟶ fieldTarget => z.left) hv

end Q473.Legendre473.RefinedCubicEval
