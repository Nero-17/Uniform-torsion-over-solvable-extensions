import CadFrameAdjoinStable

namespace Q473Plus.Cad

variable {K L M N T U V I : Type*} [Field K] [Field L] [Field M] [Field N]
    [Algebra K L] [Algebra K M] [Algebra K N]

-- CE74 2970. Transport every torsion coordinate along an embedding and a relabelling.
theorem frameAdjoin_map_reframe2970 (σ : L →ₐ[K] M)
    (r : T → I → L) (s : U → I → M) (e : T ≃ U)
    (h : ∀ t i, σ (r t i) = s (e t) i) :
    (frameAdjoin2970 K r).map σ = frameAdjoin2970 K s := by
  apply le_antisymm
  · have le : frameAdjoin2970 K r ≤ (frameAdjoin2970 K s).comap σ := by
      unfold frameAdjoin2970
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨⟨t,i⟩,rfl⟩
      change σ (r t i) ∈ frameAdjoin2970 K s
      rw [h]
      exact IntermediateField.subset_adjoin K _ ⟨(e t,i),rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    exact le hx
  · unfold frameAdjoin2970
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨u,i⟩,rfl⟩
    refine ⟨r (e.symm u) i, IntermediateField.subset_adjoin K _ ⟨(e.symm u,i),rfl⟩, ?_⟩
    exact (h (e.symm u) i).trans (congrArg (fun z => s z i) (e.apply_symm_apply u))

theorem frameAdjoin_reframe2970 (K : Type*) [Field K] [Algebra K L]
    (r : T → I → L) (e : U ≃ T) :
    frameAdjoin2970 K (fun u => r (e u)) = frameAdjoin2970 K r := by
  unfold frameAdjoin2970
  congr 1
  ext x
  constructor
  · rintro ⟨⟨u,i⟩,rfl⟩
    exact ⟨(e u,i),rfl⟩
  · rintro ⟨⟨t,i⟩,rfl⟩
    exact ⟨(e.symm t,i),congrArg (fun z => r z i) (e.apply_symm_apply t)⟩

theorem frameAdjoin_map_comp2970 (σ : L →ₐ[K] M) (τ : M →ₐ[K] N)
    (r : T → I → L) (s : U → I → M) (w : V → I → N)
    (e : T ≃ U) (f : U ≃ V)
    (h : ∀ t i, σ (r t i) = s (e t) i)
    (k : ∀ u i, τ (s u i) = w (f u) i) :
    ((frameAdjoin2970 K r).map σ).map τ = (frameAdjoin2970 K r).map (τ.comp σ) ∧
    (frameAdjoin2970 K r).map (τ.comp σ) = frameAdjoin2970 K w := by
  have direct := frameAdjoin_map_reframe2970 (τ.comp σ) r w (e.trans f)
    (fun t i => (congrArg τ (h t i)).trans (k (e t) i))
  rw [frameAdjoin_map_reframe2970 σ r s e h, frameAdjoin_map_reframe2970 τ s w f k]
  exact ⟨direct.symm, direct⟩

end Q473Plus.Cad
