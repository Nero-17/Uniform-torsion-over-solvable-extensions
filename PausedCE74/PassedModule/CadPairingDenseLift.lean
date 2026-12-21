import CadFramePairingRead
import CadDenseFrameFaithful

namespace Q473Plus.Cad
open Q473.ITateProd
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem pairing_dense_lift2970 {L W H D : Type} [Field L]
    [AddCommGroup W] [TopologicalSpace W] [Group H] [_root_.Finite H]
    [AddCommGroup D] [Module (ZMod 3) D] {m : ℕ}
    (ι : D ≃+ ↥(division W 3))
    (ρ : H →* AddAut W) (faithful : Function.Injective ρ)
    (sur : Function.Surjective (fun x : W => (3 : ℕ) • x))
    (closed : ∀ h, IsClosed {x : W | ρ h x = x})
    (dense : Dense (⋃ n : ℕ, (division W (3 ^ n) : Set W)))
    (x y : (Fin (2*m) → ZMod 3) ≃ₗ[ZMod 3] D)
    (g : (Fin (2*m) → ZMod 3) ≃ₗ[ZMod 3] (Fin (2*m) → ZMod 3))
    (u : ((Fin (2*m) → ZMod 3) ≃ₗ[ZMod 3] D) →
      ((Fin (2*m) → ZMod 3) ≃ₗ[ZMod 3] (Fin (2*m) → ZMod 3)) → L)
    (inj : Function.Injective u)
    (move : ∀ (z : (Fin (2*m) → ZMod 3) ≃ₗ[ZMod 3] D)
      (h : (Fin (2*m) → ZMod 3) ≃ₗ[ZMod 3] (Fin (2*m) → ZMod 3)) j,
      u (h.trans z) j = u z (h * j))
    (hu : ∀ j, u x j = u y (g * j))
    (p : D → D → rootsOfUnity 3 L) :
    (∀ a b, p (x a) (x b) = p (y (g a)) (y (g b))) ∧
    (∃! h : H, ∀ i, ρ h (ι (x i)).val = (ι (y (g i))).val) := by
  have eq : x = g.trans y := inj ((funext hu).trans (funext (move y g)).symm)
  have mark (i) : ι (x i) = ι (y (g i)) := by rw [eq] <;> rfl
  obtain ⟨d, left, right⟩ := frame_pairing_read2970 x u inj move p
  constructor
  · intro a b
    exact (left a b).symm.trans
      ((congrArg (fun z => d z a b) (funext hu)).trans (right y g a b))
  · refine ⟨1, ?_, ?_⟩
    · intro i
      rw [map_one, mark]
      <;> rfl
    · intro h hh
      apply dense_frame_faithful2970 (x.toAddEquiv.trans ι) ρ faithful sur closed dense
      funext i
      change ρ h (ι (x i)).val = ρ 1 (ι (x i)).val
      rw [hh, map_one, mark]
      <;> rfl

end Q473Plus.Cad
