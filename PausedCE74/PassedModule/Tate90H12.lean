import Tate80F10
import TateGeo16

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))
    {g r : ℕ}
    (w : geometricTate U.variety 3 ≃ₗ[ℤ_[3]] (FourPairs (Fin (2*g)) → ℤ_[3]))
    (e : (Fin r → ZMod 3) ≃+ ↥(division U.variety.Points 3))
    (a : GeometricUniformisation)

noncomputable def framePoints_H12 (analytic : GeometricUniformisation) :
    Quotient (Setoid.ker (frameReduction_E10 U w e)) ≃ ↥(division U.variety.Points 3) := by
  let f : Quotient (Setoid.ker (frameReduction_E10 U w e)) → (Fin r → ZMod 3) :=
    Quotient.lift (frameReduction_E10 U w e) (fun _ _ h => h)
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).trans e.toEquiv
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro s t h
    exact Quotient.sound h
  · intro y
    obtain ⟨x, hx⟩ := frameReduction_surjective_F10 U w e analytic y
    exact ⟨Quotient.mk _ x, hx⟩

theorem framePoints_mk_H12 (x : FourPairs (Fin (2*g)) → ℤ_[3]) :
    (framePoints_H12 U w e a (Quotient.mk _ x)).val = ((w.symm x).val 1).val := by
  change (e (frameReduction_E10 U w e x)).val = _
  unfold frameReduction_E10
  rw [e.apply_symm_apply] <;> rfl

noncomputable def frameToTate_H12 (analytic : GeometricUniformisation) :
    Quotient (Setoid.ker (frameReduction_E10 U w e)) ≃ Geo16Quot U.variety :=
  (framePoints_H12 U w e analytic).trans (geometricQuot473 U.variety 3 1 analytic).toEquiv.symm

theorem frameToTate_mk_H12 (x : FourPairs (Fin (2*g)) → ℤ_[3]) :
    frameToTate_H12 U w e a (Quotient.mk _ x) = QuotientAddGroup.mk (w.symm x) := by
  apply (geometricQuot473 U.variety 3 1 a).injective
  apply Subtype.ext
  change (geometricQuot473 U.variety 3 1 a
    ((geometricQuot473 U.variety 3 1 a).symm (framePoints_H12 U w e a (Quotient.mk _ x)))).val = _
  rw [AddEquiv.apply_symm_apply, framePoints_mk_H12,
    geometricQuot473_apply U.variety a 3 1 (w.symm x)]

theorem inverse_galois_H12 (σ : Field.absoluteGaloisGroup L) (q : Geo16Quot U.variety) :
    (framePoints_H12 U w e a ((frameToTate_H12 U w e a).symm
      (geo16Rep U.variety a σ q))).val =
    σ • (framePoints_H12 U w e a ((frameToTate_H12 U w e a).symm q)).val := by
  have h (z : Geo16Quot U.variety) :
      framePoints_H12 U w e a ((frameToTate_H12 U w e a).symm z) =
        geometricQuot473 U.variety 3 1 a z :=
    (framePoints_H12 U w e a).apply_symm_apply _
  rw [h, h]
  exact geo16Rep_apply U.variety a σ q

end Q473Plus

