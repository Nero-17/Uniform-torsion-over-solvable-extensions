import CadDenseLevelDescent

namespace Q473Plus.Cad
open Q473.ITateProd
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem dense_polar_subgroup_descent2970 {W U : Type}
    [AddCommGroup W] [AddCommGroup U] [TopologicalSpace W]
    (H : Subgroup (AddAut W)) [_root_.Finite H]
    {g N : ℕ} (e : (Fin (2*g) → ZMod 3) ≃+ ↥(division W 3))
    (sur : Function.Surjective (fun x : W => (3 : ℕ) • x))
    (closed : ∀ h : H, IsClosed {x : W | h.val x = x})
    (dense : Dense (⋃ n : ℕ, (division W (3 ^ n) : Set W)))
    (hN : 3 ∣ N) (f conj : W ≃+ U)
    (polar : conj.trans f.symm ∈ H)
    (level : ∀ x : ↥(division W N), conj x.val = f x.val) :
    conj = f := by
  have eq := (dense_level_descent1413 e H.subtype Subtype.val_injective
    sur closed dense hN f.toEquiv conj.toEquiv
    ⟨conj.trans f.symm, polar⟩ (fun _ => rfl) level).2
  exact AddEquiv.ext (fun x => DFunLike.congr_fun eq x)

end Q473Plus.Cad
