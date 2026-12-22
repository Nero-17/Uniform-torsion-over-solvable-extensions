import Q473Plus.Effect.FrameConjugate
import Q473Plus.Effect.PointTransform
namespace Q473Plus.Effect.Atlas.Query
open RankTables
variable {K k W R : Type} [Field K] [Field k] [Algebra K k]
    [AddCommGroup W] [Module k W] {r t p : ℕ}
variable (σ : k ≃ₐ[K] k) (f g : W ≃ₗ[k] (Fin r → k))
def frameReturn : W ≃+ W :=
  (f.toAddEquiv.trans (AddEquiv.piCongrRight fun _ : Fin r => σ.toRingEquiv.toAddEquiv)).trans
    g.symm.toAddEquiv
theorem frameReturn_smul (c : k) (x : W) :
    frameReturn σ f g (c • x) = σ c • frameReturn σ f g x := by
  apply g.injective
  change g (g.symm (σ ∘ f (c • x))) = g (σ c • g.symm (σ ∘ f x))
  rw [map_smul, map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  ext i
  simp

theorem frameReturn_stable (c : R → k) (hc : ∀ i, σ (c i) = c i)
    (q : Query R (Fin p ⊕ (Fin t × Fin r))) (u v : Fin p → k) (he : σ ∘ u = v)
    (S : Set (Fin t → W))
    (hs : ∀ z, holds c q (Sum.elim u z) ↔ inFrame f z ∈ S)
    (ht : ∀ z, holds c q (Sum.elim v z) ↔ inFrame g z ∈ S)
    (z : Fin t → W) : frameReturn σ f g ∘ z ∈ S ↔ z ∈ S := by
  let y := Function.uncurry (f ∘ z)
  have hy : inFrame f y = z := by
    funext i
    exact f.symm_apply_apply (z i)
  have h := conjugate σ c hc q (Sum.elim u y)
  rw [aut_elim,he,ht,hs,hy] at h
  exact h

theorem frameReturn_line (x : W) (hf : f x ≠ 0) (hg : g x ≠ 0)
    (h : σ ∘ normalizeProjective (f x) hf = normalizeProjective (g x) hg) :
    ∃ d : k, d ≠ 0 ∧ (frameReturn σ f g).symm x = d • x := by
  obtain ⟨a,ha,h₁⟩ := normalizeProjective_smul_witness _ hf
  obtain ⟨b,hb,h₂⟩ := normalizeProjective_smul_witness _ hg
  rw [h₁,h₂] at h
  refine ⟨σ.symm b⁻¹ * a, mul_ne_zero (by simp [hb]) ha, ?_⟩
  apply (frameReturn σ f g).injective
  rw [AddEquiv.apply_symm_apply,frameReturn_smul]
  apply g.injective
  rw [map_smul]
  change g x = _ • g (g.symm (σ ∘ f x))
  rw [LinearEquiv.apply_symm_apply,map_mul,AlgEquiv.apply_symm_apply,mul_smul]
  have he : σ a • (σ ∘ f x) = b • g x := by
    rw [← h]
    ext i
    simp
  rw [he,inv_smul_smul₀ hb]
end Q473Plus.Effect.Atlas.Query
