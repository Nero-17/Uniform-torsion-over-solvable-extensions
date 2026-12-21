import CadStableSupportSelector53

namespace Q473Plus.Cad
open MvPolynomial
variable {G K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]

theorem support_conjugates54 (S : Finset (MvPolynomial G K)) (v : G → L)
    (σ : L →ₐ[K] Ω) :
    {p : ↥S | aeval (fun j => σ (v j)) p.val ≠ 0} =
    {p : ↥S | aeval v p.val ≠ 0} := by
  have he : (aeval (fun j => σ (v j)) : MvPolynomial G K →ₐ[K] Ω) =
      σ.comp (aeval v) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  apply Set.ext
  intro p
  change (aeval (fun j => σ (v j)) : MvPolynomial G K →ₐ[K] Ω) p.val ≠ 0 ↔ aeval v p.val ≠ 0
  rw [he, AlgHom.comp_apply]
  exact not_congr ⟨fun h => σ.injective (h.trans (map_zero σ).symm), fun h => by rw [h,map_zero]⟩

theorem same_branch_conjugates54 (S : Finset (MvPolynomial G K))
    (pick : {T : Set ↥S // T.Nonempty} → ↥S)
    (hit : ∀ T, pick T ∈ T.val) (v : G → L)
    (hv : {p : ↥S | aeval v p.val ≠ 0}.Nonempty) :
    ∀ σ : L →ₐ[K] Ω, ∃ hw : {p : ↥S | aeval (fun j => σ (v j)) p.val ≠ 0}.Nonempty,
      pick ⟨_,hw⟩ = pick ⟨_,hv⟩ ∧ aeval (fun j => σ (v j)) (pick ⟨_,hv⟩).val ≠ 0 := by
  intro σ
  have eq := support_conjugates54 S v σ
  have hw : {p : ↥S | aeval (fun j => σ (v j)) p.val ≠ 0}.Nonempty := by
    rw [eq]
    exact hv
  refine ⟨hw, congrArg pick (Subtype.ext eq), ?_⟩
  change pick ⟨_,hv⟩ ∈ {p : ↥S | aeval (fun j => σ (v j)) p.val ≠ 0}
  rw [eq]
  exact hit ⟨_,hv⟩

end Q473Plus.Cad
