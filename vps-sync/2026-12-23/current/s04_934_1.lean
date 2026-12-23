import Mathlib

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
noncomputable section
namespace Q473.Reduction934
universe u
variable {U B T : Scheme.{u}}

theorem nil_le_map (f : U ⟶ B) : B.nilradical ≤ U.nilradical.map f := by
  rw [← vanishingIdeal_top, ← vanishingIdeal_top, map_vanishingIdeal]
  exact vanishingIdeal_antimono le_top

def reducedMap (f : U ⟶ B) :=
  subschemeMap U.nilradical B.nilradical f (nil_le_map f)

@[reassoc (attr := simp)]
theorem reducedMap_fac (f : U ⟶ B) :
    reducedMap f ≫ B.nilradical.subschemeι = U.nilradical.subschemeι ≫ f :=
  subschemeMap_subschemeι _ _ _ _

variable [IsReduced T]

def liftPoint (x : T ⟶ U) : T ⟶ U.nilradical.subscheme :=
  IsClosedImmersion.lift U.nilradical.subschemeι x (by
    have h := nil_le_map x
    rw [show T.nilradical = ⊥ from by apply Scheme.nilradical_eq_bot, Scheme.IdealSheafData.map_bot x] at h
    simpa using h)

@[reassoc (attr := simp)]
theorem liftPoint_fac (x : T ⟶ U) : liftPoint x ≫ U.nilradical.subschemeι = x :=
  IsClosedImmersion.lift_fac _ _ _

theorem uniqueLift (x : T ⟶ U) : ∃! y : T ⟶ U.nilradical.subscheme,
    y ≫ U.nilradical.subschemeι = x := by
  refine ⟨liftPoint x, liftPoint_fac x, fun y hy => ?_⟩
  exact (cancel_mono U.nilradical.subschemeι).mp (hy.trans (liftPoint_fac x).symm)

def fibreEquiv (f : U ⟶ B) (b : T ⟶ B) :
    {x : T ⟶ U // x ≫ f = b} ≃
      {y : T ⟶ U.nilradical.subscheme // y ≫ reducedMap f = liftPoint b} where
  toFun x := ⟨liftPoint x.val, by
    apply (cancel_mono B.nilradical.subschemeι).mp
    rw [Category.assoc, reducedMap_fac, liftPoint_fac_assoc, liftPoint_fac, x.property]⟩
  invFun y := ⟨y.val ≫ U.nilradical.subschemeι, by
    rw [Category.assoc, ← reducedMap_fac, ← Category.assoc, y.property, liftPoint_fac]⟩
  left_inv x := Subtype.ext (liftPoint_fac x.val)
  right_inv y := Subtype.ext ((cancel_mono U.nilradical.subschemeι).mp
    (liftPoint_fac (y.val ≫ U.nilradical.subschemeι)))

def fieldFibreEquiv (K : Type u) [Field K] (f : U ⟶ B)
    (b : Spec (CommRingCat.of K) ⟶ B) :
    {x : Spec (CommRingCat.of K) ⟶ U // x ≫ f = b} ≃
    {y : Spec (CommRingCat.of K) ⟶ U.nilradical.subscheme //
      y ≫ reducedMap f = liftPoint b} := fibreEquiv f b

end Q473.Reduction934
