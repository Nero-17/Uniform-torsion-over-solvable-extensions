import Q473Plus.Cad.LocalizationLift
namespace Q473Plus.Cad
variable {R L : Type} [CommRing R] [Algebra ℚ R] [Field L] [Algebra ℚ L] (f : R)
noncomputable def localEvaluation (a : R → L) (z : Localization.Away f) : L := by
  classical
  exact if h : ∃ t : Localization.Away f →ₐ[ℚ] L, ∀ r, t (algebraMap R _ r) = a r then h.choose z else 0

theorem localEvaluation_apply (a : R → L) (t : Localization.Away f →ₐ[ℚ] L)
    (h : ∀ r, t (algebraMap R _ r) = a r) (z : Localization.Away f) :
    localEvaluation f a z = t z := by
  have ex : ∃ u : Localization.Away f →ₐ[ℚ] L, ∀ r, u (algebraMap R _ r) = a r := ⟨t,h⟩
  rw [localEvaluation,dif_pos ex]
  exact DFunLike.congr_fun (localization_ext _ t (fun r => (ex.choose_spec r).trans (h r).symm)) z

theorem localEvaluation_natural (a b : R → L) (u : R ≃ₐ[ℚ] R)
    (v : Localization.Away f ≃ₐ[ℚ] Localization.Away f) (s : L ≃ₐ[ℚ] L)
    (hu : ∀ r, v (algebraMap R _ r) = algebraMap R _ (u r))
    (he : ∀ r, b r = s (a (u r))) (z : Localization.Away f) :
    localEvaluation f b z = s (localEvaluation f a (v z)) := by
  classical
  by_cases h : ∃ t : Localization.Away f →ₐ[ℚ] L, ∀ r, t (algebraMap R _ r) = a r
  · obtain ⟨t,ht⟩ := h
    let w := s.toAlgHom.comp (t.comp v.toAlgHom)
    have hw (r : R) : w (algebraMap R _ r) = b r := by
      change s (t (v (algebraMap R _ r))) = _
      rw [hu,ht,he]
    rw [localEvaluation_apply f b w hw,localEvaluation_apply f a t ht]
    rfl
  have h' : ¬ ∃ t : Localization.Away f →ₐ[ℚ] L, ∀ r, t (algebraMap R _ r) = b r := by
    rintro ⟨t,ht⟩
    apply h
    refine ⟨s.symm.toAlgHom.comp (t.comp v.symm.toAlgHom),?_⟩
    intro r
    change s.symm (t (v.symm (algebraMap R _ r))) = _
    have hv : v.symm (algebraMap R _ r) = algebraMap R _ (u.symm r) := by
      apply v.injective
      rw [v.apply_symm_apply,hu,u.apply_symm_apply]
    rw [hv,ht,he,u.apply_symm_apply,s.symm_apply_apply]
  rw [localEvaluation,localEvaluation,dif_neg h',dif_neg h,map_zero]
end Q473Plus.Cad
