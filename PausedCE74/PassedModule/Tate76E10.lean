import Tate70C10
import TateGeo46
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables
open Matrix

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))
    {g r : ℕ}

noncomputable def frameReduction_E10
    (w : geometricTate U.variety 3 ≃ₗ[ℤ_[3]] (FourPairs (Fin (2*g)) → ℤ_[3]))
    (e : (Fin r → ZMod 3) ≃+ ↥(division U.variety.Points 3))
    (x : FourPairs (Fin (2*g)) → ℤ_[3]) : Fin r → ZMod 3 :=
  e.symm ⟨(torsionPoint46 (p := 3) U.variety 1 (w.symm x)).val, by simpa using (torsionPoint46 (p := 3) U.variety 1 (w.symm x)).property⟩

theorem frameReduction_level_E10
    (w : geometricTate U.variety 3 ≃ₗ[ℤ_[3]] (FourPairs (Fin (2*g)) → ℤ_[3]))
    (e : (Fin r → ZMod 3) ≃+ ↥(division U.variety.Points 3))
    (x : FourPairs (Fin (2*g)) → ℤ_[3]) :
    (residueLevel138 U 3 (e (frameReduction_E10 U w e x))).val =
      residuePointEquiv U (torsionPoint46 (p := 3) U.variety 1 (w.symm x)).val := by
  unfold frameReduction_E10
  rw [e.apply_symm_apply]
  rfl

theorem frameReduction_unique_E10
    (w v : geometricTate U.variety 3 ≃ₗ[ℤ_[3]] (FourPairs (Fin (2*g)) → ℤ_[3]))
    (e : (Fin r → ZMod 3) ≃+ ↥(division U.variety.Points 3))
    (h : ∀ x n, residuePointEquiv U ((w.symm x).val n).val =
      residuePointEquiv U ((v.symm x).val n).val) :
    frameReduction_E10 U w e = frameReduction_E10 U v e := by
  rw [frame_unique_C10 U w v h]

theorem frameReduction_action_E10
    (w : geometricTate U.variety 3 ≃ₗ[ℤ_[3]] (FourPairs (Fin (2*g)) → ℤ_[3]))
    (e : (Fin r → ZMod 3) ≃+ ↥(division U.variety.Points 3))
    (s : Gal L) (M : Matrix (FourPairs (Fin (2*g))) (FourPairs (Fin (2*g))) ℤ_[3])
    (hw : ∀ y, w (primaryGaloisRep U.variety 3 s y) = M *ᵥ w y)
    (x : FourPairs (Fin (2*g)) → ℤ_[3]) :
    (e (frameReduction_E10 U w e (M *ᵥ x))).val =
      s • (e (frameReduction_E10 U w e x)).val := by
  have he : w.symm (M *ᵥ x) = primaryGaloisRep U.variety 3 s (w.symm x) := by
    apply w.injective
    rw [w.apply_symm_apply, hw, w.apply_symm_apply]
  unfold frameReduction_E10
  rw [e.apply_symm_apply, e.apply_symm_apply]
  change ((w.symm (M *ᵥ x)).val 1).val = s • ((w.symm x).val 1).val
  rw [he]
  rfl
end Q473Plus

