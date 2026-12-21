import P01

namespace Q473Plus.Audit.T12

variable {g : ℕ} {W Γ : Type*} [AddCommGroup W] [Module (ZMod 3) W] [Group Γ]

theorem all_level_three_frames
    (ρ : Γ →* (W ≃ₗ[ZMod 3] W))
    (α : (Fin (2*g) → ZMod 3) ≃ₗ[ZMod 3] W)
    {C : Type*} (pair : W → W → C) (x : Γ) :
    (α.trans (ρ x) = α ↔ x ∈ ρ.ker) ∧
    (∀ u v, pair ((α.trans (ρ x)) u) ((α.trans (ρ x)) v) =
      pair (ρ x (α u)) (ρ x (α v))) := by
  refine ⟨⟨?_, ?_⟩, fun _ _ => rfl⟩
  · intro h
    change ρ x = 1
    apply LinearEquiv.ext
    intro w
    obtain ⟨v, rfl⟩ := α.surjective w
    exact congrArg (fun b : (Fin (2*g) → ZMod 3) ≃ₗ[ZMod 3] W => b v) h
  · intro h
    change ρ x = 1 at h
    rw [h]
    exact LinearEquiv.ext (fun _ => rfl)

theorem frame_kernel_bound
    (ρ : Γ →* (W ≃ₗ[ZMod 3] W))
    (α : (Fin (2*g) → ZMod 3) ≃ₗ[ZMod 3] W) :
    ρ.ker.FiniteIndex ∧ ρ.ker.index ≤
      Nat.card ((Fin (2*g) → ZMod 3) ≃ₗ[ZMod 3] (Fin (2*g) → ZMod 3)) := by
  classical
  let V := Fin (2*g) → ZMod 3
  let code : Γ → (V ≃ₗ[ZMod 3] V) := fun x => (α.trans (ρ x)).trans α.symm
  letI : Finite (V ≃ₗ[ZMod 3] V) :=
    Finite.of_injective (fun b : V ≃ₗ[ZMod 3] V => (b : V → V))
      (fun _ _ h => LinearEquiv.ext (congrFun h))
  letI := Fintype.ofFinite (V ≃ₗ[ZMod 3] V)
  let t := Finset.univ.image (Function.invFun code)
  have cover : ∀ x : Γ, ∃ y ∈ t, y⁻¹ * x ∈ ρ.ker := by
    intro x
    let y := Function.invFun code (code x)
    refine ⟨y, Finset.mem_image.mpr ⟨code x, Finset.mem_univ _, rfl⟩, ?_⟩
    have h : code y = code x := Function.invFun_eq ⟨x, rfl⟩
    have he : ρ y = ρ x := by
      apply LinearEquiv.ext
      intro w
      obtain ⟨v, rfl⟩ := α.surjective w
      apply α.symm.injective
      exact congrArg (fun b : V ≃ₗ[ZMod 3] V => b v) h
    change ρ (y⁻¹ * x) = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]
  have h := P01.index_of_cover ρ.ker t cover
  refine ⟨h.1, h.2.trans ?_⟩
  change t.card ≤ Nat.card (V ≃ₗ[ZMod 3] V)
  rw [Nat.card_eq_fintype_card]
  exact Finset.card_image_le.trans (by simp)

end Q473Plus.Audit.T12
