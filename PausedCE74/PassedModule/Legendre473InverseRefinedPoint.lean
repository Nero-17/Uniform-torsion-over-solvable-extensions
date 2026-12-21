import Legendre473InverseUnifiedPoint
import Legendre473RefinedTwoLifts

noncomputable section
namespace Q473.Legendre473.RefinedDelta
open CategoryTheory AlgebraicGeometry Q473Plus.Lie
open scoped Classical
local instance : terminal19Curve.IsElliptic := ⟨terminal19_curve_smooth⟩
set_option backward.isDefEq.respectTransparency false

abbrev Source := refinedSecondRing inversePairDelta inversePairDX
def first := refinedFirstMap inversePairDelta
def second := refinedSecondMap inversePairDelta inversePairDX
def base := second.comp first
def left := base.comp sumPairLeft
def right := base.comp sumPairRight
def denInv := second (IsLocalization.Away.invSelf
  (S := refinedFirstRing inversePairDelta) inversePairDelta)
def normInv := IsLocalization.Away.invSelf (S := Source)
  (refinedNormalNum inversePairDelta inversePairDX)

private theorem mapProductOne473 {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (f : A →ₐ[ℚ] B) {d j : A} (h : d * j = 1) :
    f d * f j = 1 := by
  rw [← map_mul, h, map_one]

private theorem mapPolynomial473 {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (f : A →ₐ[ℚ] B) (d z u v : A) :
    f (refinedPolynomial473 d z u v) =
      (f d)^2 + (4 - f u - f v) * (f z)^2 := by
  simp only [refinedPolynomial473, map_add, map_mul, map_sub, map_pow, map_ofNat]

private theorem mappedDen473 : base inversePairDelta = right (y false) - left (y false) := by
  exact map_sub base (sumPairRight (y false)) (sumPairLeft (y false))

private theorem mappedZ473 : base inversePairDX = right (x false) - left (x false) := by
  exact map_sub base (sumPairRight (x false)) (sumPairLeft (x false))

theorem denEq : (right (y false)-left (y false))*denInv = 1 := by
  have h : first inversePairDelta * IsLocalization.Away.invSelf
      (S := refinedFirstRing inversePairDelta) inversePairDelta = 1 :=
    IsLocalization.Away.mul_invSelf (S := refinedFirstRing inversePairDelta) inversePairDelta
  rw [← mappedDen473]
  exact mapProductOne473 second h

theorem normEq : inversePairA (left (x false)) (right (x false))
    ((right (x false)-left (x false))*denInv)*normInv = 1 := by
  have h : second (refinedNormalNum inversePairDelta inversePairDX)*normInv = 1 :=
    IsLocalization.Away.mul_invSelf (S := Source)
      (refinedNormalNum inversePairDelta inversePairDX)
  have hnum : second (refinedNormalNum inversePairDelta inversePairDX) =
      inversePairA (left (x false)) (right (x false))
        ((right (x false)-left (x false))*denInv) := by
    change second (first (refinedSecondFactor inversePairDelta inversePairDX) *
      (IsLocalization.Away.invSelf (S := refinedFirstRing inversePairDelta)
        inversePairDelta)^2) = _
    rw [map_mul,map_pow]
    change base (refinedSecondFactor inversePairDelta inversePairDX) * denInv^2 = _
    have hm := mapPolynomial473 base inversePairDelta inversePairDX
      (sumPairLeft (x false)) (sumPairRight (x false))
    rw [mappedDen473, mappedZ473] at hm
    unfold refinedSecondFactor
    rw [hm]
    change ((right (y false)-left (y false))^2 +
      (4-left (x false)-right (x false))*(right (x false)-left (x false))^2) *
      denInv^2 = _
    unfold inversePairA
    rw [add_mul, ← mul_pow,denEq]
    ring
  rw [← hnum]
  exact h

variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]
    (g : Source →ₐ[ℚ] K)

theorem fieldDen : ((g.comp right) (y false)-(g.comp left) (y false))*g denInv = 1 := by
  simpa only [AlgHom.comp_apply,map_mul,map_sub,map_one] using congrArg g denEq

theorem fieldNorm : inversePairA ((g.comp left) (x false)) ((g.comp right) (x false))
    (((g.comp right) (x false)-(g.comp left) (x false))*g denInv)*g normInv = 1 := by
  simpa only [AlgHom.comp_apply,inversePairA,map_add,map_mul,map_sub,map_pow,
    map_one,map_ofNat] using congrArg g normEq

theorem refinedInversePoint :
    inversePairMorphism (g.comp left) (g.comp right) (g denInv) (g normInv)
      (fieldDen g) (fieldNorm g) =
    (fieldPoint ((pointEquiv K).symm
      (pointEquiv K (some (finiteEquiv K (g.comp left))) +
       pointEquiv K (some (finiteEquiv K (g.comp right)))))).left :=
  inverseUnifiedMorphism _ _ _ _ (fieldDen g) (fieldNorm g)

end Q473.Legendre473.RefinedDelta
