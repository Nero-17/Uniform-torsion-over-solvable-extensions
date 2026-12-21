import CadDenseFrameFaithful

namespace Q473Plus.Cad
open Q473.ITateProd
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem dense_level_descent1413 {W H U : Type}
    [AddCommGroup W] [TopologicalSpace W] [Group H] [_root_.Finite H]
    {g N : ℕ} (e : (Fin (2*g) → ZMod 3) ≃+ ↥(division W 3))
    (ρ : H →* AddAut W) (faithful : Function.Injective ρ)
    (sur : Function.Surjective (fun x : W => (3 : ℕ) • x))
    (closed : ∀ h, IsClosed {x : W | ρ h x = x})
    (dense : Dense (⋃ n : ℕ, (division W (3 ^ n) : Set W)))
    (hN : 3 ∣ N) (f conj : W ≃ U) (h : H)
    (diff : ∀ x, ρ h x = f.symm (conj x))
    (level : ∀ x : ↥(division W N), conj x.val = f x.val) :
    h = 1 ∧ conj = f := by
  have triv : h = 1 := by
    apply dense_frame_faithful2970 e ρ faithful sur closed dense
    funext i
    have hi : (3 : ℕ) • (e i).val = 0 := (e i).property
    have hn : N • (e i).val = 0 := by
      obtain ⟨k, rfl⟩ := hN
      rw [Nat.mul_comm, mul_smul, hi, smul_zero]
    have eq : conj (e i).val = f (e i).val := level ⟨_, hn⟩
    change ρ h (e i).val = ρ 1 (e i).val
    rw [diff, eq, f.symm_apply_apply, map_one]
    <;> rfl
  refine ⟨triv, ?_⟩
  apply Equiv.ext
  intro x
  have eq := diff x
  rw [triv, map_one] at eq
  exact f.symm.injective (eq.symm.trans (f.symm_apply_apply x).symm)

end Q473Plus.Cad
