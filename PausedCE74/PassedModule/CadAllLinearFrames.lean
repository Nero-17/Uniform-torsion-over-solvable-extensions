import CadRegularMarking

namespace Q473Plus.Cad

/-- All linear frames are allowed. No alternating form is fixed on the source. -/
theorem all_linear_frames2970
    {K L V W : Type} [Field K] [Field L] [Algebra K L] [Infinite K]
    [FiniteDimensional K L] [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 3) V] [Module (ZMod 3) W]
    (e : V ≃ₗ[ZMod 3] W)
    (ρ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W)) (faithful : Function.Injective ρ) :
    ∃ u : (V ≃ₗ[ZMod 3] W) → (V ≃ₗ[ZMod 3] V) → L,
      Function.Injective u ∧
      (∀ (x : V ≃ₗ[ZMod 3] W) (h j : V ≃ₗ[ZMod 3] V), u (h.trans x) j = u x (h * j)) ∧
      (∀ σ (x : V ≃ₗ[ZMod 3] W) j, u (x.trans (ρ σ)) j = σ (u x j)) ∧
      (∀ σ, ∃! a : V ≃ₗ[ZMod 3] V, e.trans (ρ σ) = a.trans e ∧
        ∀ j, σ (u e j) = u e (a * j)) := by
  let frame : (V ≃ₗ[ZMod 3] V) ≃ (V ≃ₗ[ZMod 3] W) :=
    { toFun := fun g => g.trans e
      invFun := fun x => x.trans e.symm
      left_inv := by intro g; ext v; simp
      right_inv := by intro x; ext v; simp }
  let χ : (L ≃ₐ[K] L) →* (V ≃ₗ[ZMod 3] V) :=
    { toFun := fun σ => (e.trans (ρ σ)).trans e.symm
      map_one' := by ext v; simp
      map_mul' := by intro σ τ; ext v; simp }
  have inj : Function.Injective χ := by
    intro σ τ h
    apply faithful
    ext w
    obtain ⟨v,rfl⟩ := e.surjective w
    apply e.symm.injective
    exact DFunLike.congr_fun h v
  have he : frame 1 = e := by ext v; rfl
  have tr : ∀ σ g, (frame g).trans (ρ σ) = frame (χ σ * g) := by
    intro σ g
    ext v
    change ρ σ (e (g v)) = e (e.symm (ρ σ (e (g v))))
    rw [e.apply_symm_apply]
  obtain ⟨u,hu,act,gal,diag⟩ := regular_free_marking2970 χ inj frame
    (fun σ x => x.trans (ρ σ)) tr
  refine ⟨u,hu,?_,gal,?_⟩
  · intro x h j
    obtain ⟨g,rfl⟩ := frame.surjective x
    exact act g h j
  · intro σ
    have h := diag σ
    rw [he] at h
    exact h

end Q473Plus.Cad

