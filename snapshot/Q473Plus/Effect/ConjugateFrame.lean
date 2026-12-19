import Q473Plus.Effect.MarkedFrames
namespace Q473Plus.Effect.Atlas
variable {k K V : Type} [Field K] [Field k] [Algebra K k]
    [AddCommGroup V] [Module k V] {r : ℕ}

noncomputable def conjugate_frame (σ : k ≃ₐ[K] k)
    (a : V ≃+ V) (ha : ∀ c : k, ∀ x, a (c • x) = σ c • a x) (f : V ≃ₗ[k] (Fin r → k)) :
    V ≃ₗ[k] (Fin r → k) where
  toFun x := σ ∘ f (a.symm x)
  invFun y := a (f.symm (σ.symm ∘ y))
  left_inv x := by
    simp [Function.comp_def]
  right_inv y := by
    ext j
    simp [Function.comp_def]
  map_add' x y := by
    ext j
    simp
  map_smul' c x := by
    ext j
    have e : a.symm (c • x) = σ.symm c • a.symm x := by
      apply a.injective
      rw [ha,σ.apply_symm_apply,a.apply_symm_apply,a.apply_symm_apply]
    simp [e,Pi.smul_apply,smul_eq_mul]

end Q473Plus.Effect.Atlas
