import Tate90H12

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables

private noncomputable def transport_J12 {X : Type} [AddCommGroup X] {r : ℕ}
    (f : X ≃+ (Fin r → ZMod 3)) : Module (ZMod 3) X where
  smul c x := f.symm (c • f x)
  one_smul x := by change f.symm ((1 : ZMod 3) • f x) = x; simp
  mul_smul c d x := by
    change f.symm ((c*d) • f x) = f.symm (c • f (f.symm (d • f x)))
    rw [f.apply_symm_apply, mul_smul]
  smul_zero c := by change f.symm (c • f 0) = 0; simp
  smul_add c x y := by
    change f.symm (c • f (x+y)) = f.symm (c • f x) + f.symm (c • f y)
    rw [map_add, smul_add, map_add]
  add_smul c d x := by
    change f.symm ((c+d) • f x) = f.symm (c • f x) + f.symm (d • f x)
    rw [add_smul, map_add]
  zero_smul x := by change f.symm ((0 : ZMod 3) • f x) = 0; simp

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))
    {g r : ℕ}
    (w : geometricTate U.variety 3 ≃ₗ[ℤ_[3]] (FourPairs (Fin (2*g)) → ℤ_[3]))
    (e : (Fin r → ZMod 3) ≃+ ↥(division U.variety.Points 3))
    (a : GeometricUniformisation)

noncomputable def quotientCoordinates_J12 : Geo16Quot U.variety ≃+ (Fin r → ZMod 3) :=
  (geometricQuot473 U.variety 3 1 a).trans e.symm

noncomputable def quotientModule_J12 : Module (ZMod 3) (Geo16Quot U.variety) :=
  transport_J12 (quotientCoordinates_J12 U e a)

noncomputable def quotientLinear_J12 :
    letI := quotientModule_J12 U e a
    Geo16Quot U.variety ≃ₗ[ZMod 3] (Fin r → ZMod 3) := by
  letI := quotientModule_J12 U e a
  let f := quotientCoordinates_J12 U e a
  exact { f with
    map_smul' := fun c x => by
      change f (f.symm (c • f x)) = c • f x
      exact f.apply_symm_apply _ }

theorem quotient_scalar_J12 (c : ZMod 3) (q : Geo16Quot U.variety) :
    letI := quotientModule_J12 U e a
    c • q = c.val • q := by
  letI := quotientModule_J12 U e a
  change c • q = c.val • q
  rw [← Nat.cast_smul_eq_nsmul (R := ZMod 3), ZMod.natCast_zmod_val]

theorem quotient_frame_J12 (x : FourPairs (Fin (2*g)) → ℤ_[3]) :
    quotientCoordinates_J12 U e a (frameToTate_H12 U w e a (Quotient.mk _ x)) =
      frameReduction_E10 U w e x := by
  rw [frameToTate_mk_H12]
  apply e.injective
  change e (e.symm _) = _
  rw [e.apply_symm_apply]
  unfold frameReduction_E10
  rw [e.apply_symm_apply]
  exact Subtype.ext (geometricQuot473_apply U.variety a 3 1 (w.symm x))

theorem inverse_frame_J12 (σ : Field.absoluteGaloisGroup L) (v : Fin r → ZMod 3) :
    (geometricQuot473 U.variety 3 1 a
      (geo16Rep U.variety a σ ((quotientCoordinates_J12 U e a).symm v))).val =
      σ • (e v).val := by
  rw [geo16Rep_apply]
  change σ • (geometricQuot473 U.variety 3 1 a
    ((geometricQuot473 U.variety 3 1 a).symm (e v))).val = _
  rw [AddEquiv.apply_symm_apply]

end Q473Plus
