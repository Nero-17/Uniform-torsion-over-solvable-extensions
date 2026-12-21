import CadFrameDenseRigid

namespace Q473Plus.Cad
open Q473.ITateProd
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem dense_frame_faithful2970 {W H : Type}
    [AddCommGroup W] [TopologicalSpace W] [Group H] [_root_.Finite H]
    {g : ℕ} (e : (Fin (2*g) → ZMod 3) ≃+ ↥(division W 3))
    (ρ : H →* AddAut W) (faithful : Function.Injective ρ)
    (sur : Function.Surjective (fun x : W => (3 : ℕ) • x))
    (closed : ∀ h, IsClosed {x : W | ρ h x = x})
    (dense : Dense (⋃ n : ℕ, (division W (3 ^ n) : Set W))) :
    Function.Injective (fun h : H => fun i => ρ h (e i).val) := by
  intro a b hab
  have fixed : ∀ i, ρ (b⁻¹ * a) (e i).val = (e i).val := by
    intro i
    rw [map_mul, map_inv]
    change (ρ b)⁻¹ (ρ a (e i).val) = (e i).val
    have eq : ρ a (e i).val = ρ b (e i).val := congrFun hab i
    rw [eq]
    exact (ρ b).symm_apply_apply _
  have h := frame_dense_rigid2970 e (ρ (b⁻¹ * a))
    (finiteImageCadFrameTowerRigid ρ (b⁻¹ * a)) fixed sur (closed _) dense
  have k : b⁻¹ * a = 1 := faithful (h.trans (map_one ρ).symm)
  exact (inv_mul_eq_one.mp k).symm

end Q473Plus.Cad
