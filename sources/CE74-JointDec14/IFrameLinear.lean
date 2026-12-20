import FiniteFrame53

namespace Q473Plus.Cad

noncomputable section

variable (V W : Type*) [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]
variable {Γ : Type*} [Group Γ]

theorem frameFinite473 [Finite V] [Finite W] : Finite (V ≃ₗ[ZMod 3] W) :=
  Finite.of_injective (fun m : V ≃ₗ[ZMod 3] W => (m : V → W))
    (fun _ _ h => LinearEquiv.ext (congrFun h))

@[instance_reducible] def framePre473 : MulAction (V ≃ₗ[ZMod 3] V) (V ≃ₗ[ZMod 3] W) where
  smul g m := g.symm.trans m
  one_smul _ := by exact LinearEquiv.ext (fun _ => rfl)
  mul_smul _ _ _ := by exact LinearEquiv.ext (fun _ => rfl)

variable {W}

@[instance_reducible] def framePost473 (ρ : Γ →* (W ≃ₗ[ZMod 3] W)) :
    MulAction Γ (V ≃ₗ[ZMod 3] W) where
  smul σ m := m.trans (ρ σ)
  one_smul m := by
    change m.trans (ρ 1) = m
    rw [map_one]
    exact LinearEquiv.ext (fun _ => rfl)
  mul_smul σ τ m := by
    change m.trans (ρ (σ * τ)) = (m.trans (ρ τ)).trans (ρ σ)
    rw [map_mul]
    exact LinearEquiv.ext (fun _ => rfl)

variable {V}

theorem frameCommute473 (ρ : Γ →* (W ≃ₗ[ZMod 3] W)) :
    letI := framePre473 V W
    letI := framePost473 V ρ
    ∀ (σ : Γ) (g : V ≃ₗ[ZMod 3] V) (m : V ≃ₗ[ZMod 3] W),
      σ • (g • m) = g • (σ • m) := by
  intro σ g m
  apply LinearEquiv.ext
  intro x
  rfl

theorem frameFree473 :
    letI := framePre473 V W
    ∀ (m : V ≃ₗ[ZMod 3] W) (g : V ≃ₗ[ZMod 3] V), g • m = m → g = 1 := by
  intro m g h
  apply LinearEquiv.ext
  intro x
  have hx : m (g.symm (g x)) = m (g x) :=
    congrArg (fun e : V ≃ₗ[ZMod 3] W => e (g x)) h
  rw [g.symm_apply_apply] at hx
  exact m.injective hx.symm

theorem frameTrans473 :
    letI := framePre473 V W
    ∀ m n : V ≃ₗ[ZMod 3] W, ∃ g : V ≃ₗ[ZMod 3] V, g • m = n := by
  intro m n
  refine ⟨m.trans n.symm, ?_⟩
  apply LinearEquiv.ext
  intro x
  change m (m.symm (n x)) = n x
  exact m.apply_symm_apply (n x)

end
end Q473Plus.Cad

