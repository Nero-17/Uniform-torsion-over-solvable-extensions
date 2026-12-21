import Q473Plus.Cad.ResidueSpecialization

namespace Q473Plus.Cad.StalkAction

variable {K L G Γ ι : Type*} [Field K] [Field L] [Algebra K L]
  [Normal K L] [Group G] [Group Γ] [MulAction G ι]

theorem branch_collision2947 (A : StalkAction G Γ ι)
    (E : IntermediateField K L) (σ : (L ≃ₐ[K] L) →* G)
    (τ : (L ≃ₐ[E] L) →* Γ) (e : (E →ₐ[K] L) ≃ ι)
    (he : ∀ g : L ≃ₐ[K] L, e (g.toAlgHom.comp E.val) = σ g • e E.val)
    (hc : ∀ g : L ≃ₐ[E] L, A.act (σ (g.restrictScalars K)) (e E.val) = τ g)
    (a : G) (j : ι) :
    ∃ b : G, b • e E.val = j ∧
      σ.range.map (MulAut.conj b).toMonoidHom = σ.range.map (MulAut.conj a).toMonoidHom ∧
      blockImage (MulAction.stabilizer G j) (A.onBlock j)
        (σ.range.map (MulAut.conj a).toMonoidHom) =
        τ.range.map (MulAut.conj (A.act b (e E.val))).toMonoidHom := by
  obtain ⟨f,hf⟩ := e.surjective (a⁻¹ • j)
  obtain ⟨g,hg⟩ := residue_transitive E E.val f
  have move : (a * σ g) • e E.val = j := by
    rw [mul_smul, ← he, hg, hf, smul_inv_smul]
  have same : σ.range.map (MulAut.conj (a * σ g)).toMonoidHom =
      σ.range.map (MulAut.conj a).toMonoidHom := by
    ext x
    constructor
    · rintro ⟨_, ⟨h,rfl⟩, rfl⟩
      refine ⟨σ (g * h * g⁻¹), ⟨_,rfl⟩, ?_⟩
      change a * σ (g * h * g⁻¹) * a⁻¹ = (a * σ g) * σ h * (a * σ g)⁻¹
      simp only [map_mul, map_inv, mul_inv_rev, mul_assoc]
    · rintro ⟨_, ⟨h,rfl⟩, rfl⟩
      refine ⟨σ (g⁻¹ * h * g), ⟨_,rfl⟩, ?_⟩
      change (a * σ g) * σ (g⁻¹ * h * g) * (a * σ g)⁻¹ = a * σ h * a⁻¹
      simp [mul_assoc]
  refine ⟨a * σ g, move, same, ?_⟩
  have h := A.image_conjugate σ.range (a * σ g) (e E.val)
  rw [move, same, A.specialization_image E σ τ e he hc] at h
  exact h

end Q473Plus.Cad.StalkAction
