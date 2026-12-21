import Legendre473SecantSpecPair

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {L : Type} [Field L] [Algebra ℚ L] [CharZero L]

theorem secant_canonical_pair (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    (a b : FinitePoint L) (hx : a.val.1 ≠ b.val.1)
    (agree : ∀ (p q : Chart false →ₐ[ℚ] L) (u : secantOpenRing p q →ₐ[ℚ] L),
       (∀ t : L, u (algebraMap L (secantOpenRing p q) t) = t) →
       (prod.lift (fieldChart p) (fieldChart q) ≫ plus).left =
         Spec.map (CommRingCat.ofHom u.toRingHom) ≫ secantOpenMorphism p q) :
    prod.lift (fieldPoint (some a)) (fieldPoint (some b)) ≫ plus =
      fieldPoint ((pointEquiv L).symm (pointEquiv L (some a) + pointEquiv L (some b))) := by
  let p := (finiteEquiv L).symm a
  let q := (finiteEquiv L).symm b
  have ha : finiteEquiv L p = a := (finiteEquiv L).apply_symm_apply a
  have hb : finiteEquiv L q = b := (finiteEquiv L).apply_symm_apply b
  have ax : p (x false) = a.val.1 := congrArg (fun z : FinitePoint L => z.val.1) ha
  have ay : p (y false) = a.val.2 := congrArg (fun z : FinitePoint L => z.val.2) ha
  have bx : q (x false) = b.val.1 := congrArg (fun z : FinitePoint L => z.val.1) hb
  have by' : q (y false) = b.val.2 := congrArg (fun z : FinitePoint L => z.val.2) hb
  have hunit : IsUnit (q (x false) - p (x false)) := by
    rw [bx, ax]
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hx.symm)
  let f : secantOpenRing p q →+* L :=
    IsLocalization.Away.lift (q (x false) - p (x false)) hunit
      (g := RingHom.id L)
  have hf (t : L) : f (algebraMap L (secantOpenRing p q) t) = t := by
    simp [f, IsLocalization.Away.lift]
  let u : secantOpenRing p q →ₐ[ℚ] L :=
    { f with
      commutes' := fun r => by
        rw [IsScalarTower.algebraMap_apply ℚ L (secantOpenRing p q)]
        exact hf _ }
  have hu (t : L) : u (algebraMap L (secantOpenRing p q) t) = t := hf t
  exact secant_spec_pair plus p q u a b ((hu _).trans ax) ((hu _).trans ay)
    ((hu _).trans bx) ((hu _).trans by') (agree p q u hu)

end Q473.Legendre473
