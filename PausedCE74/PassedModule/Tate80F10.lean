import Tate76E10
import IRigidGeometricQuot

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))
    {g r : ℕ}
    (w : geometricTate U.variety 3 ≃ₗ[ℤ_[3]] (FourPairs (Fin (2*g)) → ℤ_[3]))
    (e : (Fin r → ZMod 3) ≃+ ↥(division U.variety.Points 3))

theorem frameReduction_surjective_F10 (analytic : GeometricUniformisation) :
    Function.Surjective (frameReduction_E10 U w e) := by
  have sur : Function.Surjective (torsionPoint46 (p := 3) U.variety 1) := by
    intro y
    obtain ⟨q, rfl⟩ := (geometricQuot473 U.variety 3 1 analytic).surjective y
    refine Quotient.inductionOn q ?_
    intro z
    exact ⟨z, rfl⟩
  intro y
  obtain ⟨z, hz⟩ := sur ⟨(e y).val, by simpa using (e y).property⟩
  refine ⟨w z, ?_⟩
  apply e.injective
  unfold frameReduction_E10
  rw [e.apply_symm_apply]
  apply Subtype.ext
  change (torsionPoint46 (p := 3) U.variety 1 (w.symm (w z))).val = (e y).val
  rw [w.symm_apply_apply, hz]

theorem frameReduction_eq_F10 (x y : FourPairs (Fin (2*g)) → ℤ_[3]) :
    frameReduction_E10 U w e x = frameReduction_E10 U w e y ↔
      torsionPoint46 (p := 3) U.variety 1 (w.symm x) =
        torsionPoint46 (p := 3) U.variety 1 (w.symm y) := by
  unfold frameReduction_E10
  rw [e.symm.injective.eq_iff]
  constructor
  · intro h
    exact Subtype.ext (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext (congrArg Subtype.val h)

theorem frameRepresentation_eq_F10 (analytic : GeometricUniformisation)
    (R S : (Fin r → ZMod 3) → (Fin r → ZMod 3)) :
    R = S ↔ ∀ x, R (frameReduction_E10 U w e x) = S (frameReduction_E10 U w e x) := by
  constructor
  · rintro rfl x
    rfl
  · intro h
    funext y
    obtain ⟨x, rfl⟩ := frameReduction_surjective_F10 U w e analytic y
    exact h x
end Q473Plus
