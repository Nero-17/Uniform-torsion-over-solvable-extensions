import Legendre473SecantPairCases
import Legendre473SecantPullback

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem secant_spec_pair {R L : Type} [CommRing R] [Algebra ℚ R]
    [Field L] [Algebra ℚ L] [CharZero L]
    (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    (p q : Chart false →ₐ[ℚ] R) (u : secantOpenRing p q →ₐ[ℚ] L)
    (a b : FinitePoint L)
    (ax : u (algebraMap R (secantOpenRing p q) (p (x false))) = a.val.1)
    (ay : u (algebraMap R (secantOpenRing p q) (p (y false))) = a.val.2)
    (bx : u (algebraMap R (secantOpenRing p q) (q (x false))) = b.val.1)
    (by' : u (algebraMap R (secantOpenRing p q) (q (y false))) = b.val.2)
    (agree : (prod.lift (fieldPoint (some a)) (fieldPoint (some b)) ≫ plus).left =
      Spec.map (CommRingCat.ofHom u.toRingHom) ≫ secantOpenMorphism p q) :
    prod.lift (fieldPoint (some a)) (fieldPoint (some b)) ≫ plus =
      fieldPoint ((pointEquiv L).symm (pointEquiv L (some a) + pointEquiv L (some b))) := by
  let i := IsScalarTower.toAlgHom ℚ R (secantOpenRing p q)
  let d := IsLocalization.Away.invSelf (S := secantOpenRing p q) (q (x false) - p (x false))
  have hd : ((i.comp q) (x false) - (i.comp p) (x false)) * d = 1 := by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ← map_sub]
    exact IsLocalization.Away.mul_invSelf (S := secantOpenRing p q) _
  have hd' : (b.val.1 - a.val.1) * u d = 1 := by
    rw [← bx, ← ax, ← map_sub, ← map_mul, ← map_one u]
    exact congrArg u hd
  have hx : a.val.1 ≠ b.val.1 := by
    intro h
    rw [h, sub_self, zero_mul] at hd'
    exact zero_ne_one hd'
  let f := u.comp (secantOpenEval p q)
  let r := finiteEquiv L f
  have hc := secantEval_coordinates (i.comp p) (i.comp q) d hd
  have hu := congrArg u hc.1
  have hv := congrArg u hc.2
  have ax' : u ((i.comp p) (x false)) = a.val.1 := ax
  have ay' : u ((i.comp p) (y false)) = a.val.2 := ay
  have bx' : u ((i.comp q) (x false)) = b.val.1 := bx
  have by'' : u ((i.comp q) (y false)) = b.val.2 := by'
  simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, ax', ay', bx', by''] at hu hv
  apply secant_pair_field_case plus a b r (u d) hx hd'
  · exact hu
  · rw [show r.val.1 = ((b.val.2 - a.val.2) * u d)^2 + 4 - a.val.1 - b.val.1 from hu]
    exact hv
  · apply Over.OverMorphism.ext
    rw [agree, secantOpenMorphism_pullback]
    change _ = (fieldChart ((finiteEquiv L).symm (finiteEquiv L f))).left
    rw [Equiv.symm_apply_apply]
    rfl

end Q473.Legendre473
