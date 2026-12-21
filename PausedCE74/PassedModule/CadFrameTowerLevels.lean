import CadFrameTowerRigid
import IRigidExact

namespace Q473Plus.Cad
open Q473.ITateProd
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem frame_fixed_all_three_levels2970 {W : Type} [AddCommGroup W] {g : ℕ}
    (e : (Fin (2*g) → ZMod 3) ≃+ ↥(division W 3))
    (a : AddAut W) (finite : IsOfFinOrder a)
    (fixed : ∀ i, a (e i).val = (e i).val)
    (sur : Function.Surjective (fun x : W => (3 : ℕ) • x))
    (n : ℕ) (x : ↥(division W (3 ^ n))) : a x.val = x.val := by
  obtain ⟨y, rfl⟩ := levelProjection_surjective (M := W) (p := 3) ℤ sur n x
  have h := frameTower_rigid2970 e a finite fixed
  exact congrArg (fun z : tower ℤ 3 W => z.val n) (DFunLike.congr_fun h y)

theorem polarized_frame_levels2970 {W H : Type} [AddCommGroup W] [Group H] [Finite H]
    {g : ℕ} (e : (Fin (2*g) → ZMod 3) ≃+ ↥(division W 3))
    (ρ : H →* AddAut W)
    (sur : Function.Surjective (fun x : W => (3 : ℕ) • x))
    (detect : ∀ h : H, (∀ n : ℕ, ∀ x : ↥(division W (3 ^ n)), ρ h x.val = x.val) → h = 1)
    (h : H) (fixed : ∀ i, ρ h (e i).val = (e i).val) : h = 1 :=
  detect h (frame_fixed_all_three_levels2970 e (ρ h)
    (finiteImageCadFrameTowerRigid ρ (h)) fixed sur)

end Q473Plus.Cad
