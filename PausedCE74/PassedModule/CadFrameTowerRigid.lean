import CadFrameTowerSeparated
import CadTateThreeRigid

namespace Q473Plus.Cad
open Q473.ITateProd
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem finiteImageCadFrameTowerRigid {G M : Type*} [Group G] [_root_.Finite G] [Monoid M]
    (ρ : G →* M) (x : G) : IsOfFinOrder (ρ x) := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite x)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  rw [← map_pow, h, map_one]

theorem frameTower_rigid2970 {W : Type} [AddCommGroup W] {g : ℕ}
    (e : (Fin (2*g) → ZMod 3) ≃+ ↥(division W 3))
    (a : AddAut W) (finite : IsOfFinOrder a)
    (fixed : ∀ i, a (e i).val = (e i).val) :
    frameTowerHom2970 ℤ a = 1 :=
  tateThreeRigid2970 frameTower_cancel2970 frameTower_separated2970
    (frameTowerHom2970 ℤ a) (frameTowerAut_finiteOrder2970 ℤ a finite)
    (frameTower_congruent_three2970 e a fixed)

theorem polarized_frame_kernel2970 {W H : Type} [AddCommGroup W] [Group H] [Finite H]
    {g : ℕ} (e : (Fin (2*g) → ZMod 3) ≃+ ↥(division W 3))
    (ρ : H →* AddAut W) (faithful : Function.Injective ((frameTowerHom2970 ℤ).comp ρ))
    (h : H) (fixed : ∀ i, ρ h (e i).val = (e i).val) : h = 1 := by
  apply faithful
  rw [map_one]
  exact frameTower_rigid2970 e (ρ h) (finiteImageCadFrameTowerRigid ρ (h)) fixed

end Q473Plus.Cad
