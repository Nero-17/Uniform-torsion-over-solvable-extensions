import CadAllLinearFrames

namespace Q473Plus.Cad

theorem actualRep_all_changes2970
    {K L V W : Type} [Field K] [Field L] [Algebra K L] [Infinite K]
    [FiniteDimensional K L] [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 3) V] [Module (ZMod 3) W]
    (e : V ≃ₗ[ZMod 3] W)
    (ρ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W)) (faithful : Function.Injective ρ) :
    ∃ χ : (L ≃ₐ[K] L) →* (V ≃ₗ[ZMod 3] V),
      Function.Injective χ ∧
      ∃ u : (V ≃ₗ[ZMod 3] W) → (V ≃ₗ[ZMod 3] V) → L,
        Function.Injective u ∧
        ∀ (b : V ≃ₗ[ZMod 3] V) (σ : L ≃ₐ[K] L),
          (b.trans e).trans (ρ σ) = (b⁻¹ * χ σ * b).trans (b.trans e) ∧
          ∀ j, σ (u (b.trans e) j) = u (b.trans e) ((b⁻¹ * χ σ * b) * j) := by
  let χ : (L ≃ₐ[K] L) →* (V ≃ₗ[ZMod 3] V) :=
    { toFun := fun σ => (e.trans (ρ σ)).trans e.symm
      map_one' := by ext v; simp
      map_mul' := by intro σ τ; ext v; simp }
  obtain ⟨u, hu, act, gal, _⟩ := all_linear_frames2970 e ρ faithful
  refine ⟨χ, ?_, u, hu, ?_⟩
  · intro σ τ h
    apply faithful
    apply LinearEquiv.ext
    intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    apply e.symm.injective
    exact DFunLike.congr_fun h v
  · intro b σ
    have h : (b.trans e).trans (ρ σ) = (b⁻¹ * χ σ * b).trans (b.trans e) := by
      apply LinearEquiv.ext
      intro x
      change ρ σ (e (b x)) = e (b (b.symm (e.symm (ρ σ (e (b x))))))
      rw [b.apply_symm_apply, e.apply_symm_apply]
    refine ⟨h, ?_⟩
    intro j
    rw [← gal σ (b.trans e) j, h, act]

end Q473Plus.Cad
