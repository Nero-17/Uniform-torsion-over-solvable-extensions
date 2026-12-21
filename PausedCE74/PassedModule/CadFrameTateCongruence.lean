import CadFrameDivisionRigid
import IRigidKernel

namespace Q473Plus.Cad
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd

variable {R : Type*} [CommRing R] {W : Type} [AddCommGroup W] [Module R W]

def frameTowerMap2970 (a : W ≃+ W) (x : tower R 3 W) : tower R 3 W :=
  ⟨fun n => a (x.val n), by
    refine ⟨?_, ?_⟩
    · change a (x.val 0) = 0
      rw [x.property.1, map_zero]
    · intro n
      exact rigidTateCompat473 a 3 n (levelProjection R 3 (n+1) x)
        (levelProjection R 3 n x) (level_compatible x n)⟩

def frameTowerAut2970 (a : W ≃+ W) : tower R 3 W ≃+ tower R 3 W where
  toFun := frameTowerMap2970 a
  invFun := frameTowerMap2970 a.symm
  left_inv x := by
    apply Subtype.ext
    funext n
    exact a.symm_apply_apply (x.val n)
  right_inv x := by
    apply Subtype.ext
    funext n
    exact a.apply_symm_apply (x.val n)
  map_add' x y := by
    apply Subtype.ext
    funext n
    exact map_add a (x.val n) (y.val n)

theorem frameTower_congruent_three2970 {g : ℕ}
    (e : (Fin (2*g) → ZMod 3) ≃+ ↥(division W 3))
    (a : W ≃+ W) (fixed : ∀ i, a (e i).val = (e i).val)
    (x : tower R 3 W) :
    ∃ y : tower R 3 W, frameTowerAut2970 a x - x = (3 : ℕ) • y := by
  have h := (fixed_frame_division_three2970 e a).mp fixed
  have hx : (3 : ℕ) • x.val 1 = 0 := by
    simpa only [pow_one] using
      (show ((3 : ℕ) ^ 1) • x.val 1 = 0 from (levelProjection R 3 1 x).property)
  have he : a (x.val 1) = x.val 1 :=
    congrArg Subtype.val (DFunLike.congr_fun h (⟨x.val 1, hx⟩ : ↥(division W 3)))
  have hk : frameTowerAut2970 a x - x ∈ (levelProjection R 3 1).ker := by
    rw [AddMonoidHom.mem_ker]
    apply Subtype.ext
    change a (x.val 1) - x.val 1 = 0
    exact sub_eq_zero.mpr he
  obtain ⟨y, hy⟩ := (level_kernel (frameTowerAut2970 a x - x) 1).mp hk
  exact ⟨y, by simpa only [pow_one] using hy.symm⟩

end Q473Plus.Cad
