import Mathlib

namespace Q473Plus.Cad

theorem restriction_cosets_inject_embeddings {K E Ω : Type*}
    [Field K] [Field E] [Field Ω] [Algebra K E] [Algebra K Ω]
    (ι : E →ₐ[K] Ω) (H : Subgroup (Ω ≃ₐ[K] Ω))
    (hfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ x : E, σ (ι x) = ι x) → σ ∈ H) :
    ∃ f : ((Ω ≃ₐ[K] Ω) ⧸ H) → (E →ₐ[K] Ω), Function.Injective f := by
  classical
  refine ⟨fun q => q.out.toAlgHom.comp ι, ?_⟩
  intro q r h
  have hmem : q.out⁻¹ * r.out ∈ H := by
    apply hfix
    intro x
    have hx : q.out (ι x) = r.out (ι x) := DFunLike.congr_fun h x
    change q.out.symm (r.out (ι x)) = ι x
    rw [← hx]
    exact q.out.symm_apply_apply (ι x)
  have heq : (↑q.out : (Ω ≃ₐ[K] Ω) ⧸ H) = ↑r.out := QuotientGroup.eq.mpr hmem
  exact (Quotient.out_eq q).symm.trans (heq.trans (Quotient.out_eq r))

theorem nonnormal_index473 {K E Ω : Type*}
    [Field K] [Field E] [Field Ω] [Algebra K E] [Algebra K Ω]
    [CharZero K] [IsAlgClosed Ω] [FiniteDimensional K E]
    (ι : E →ₐ[K] Ω) (H : Subgroup (Ω ≃ₐ[K] Ω))
    (hfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ x : E, σ (ι x) = ι x) → σ ∈ H) :
    0 < H.index ∧ H.index ≤ Module.finrank K E := by
  classical
  obtain ⟨f,hf⟩ := restriction_cosets_inject_embeddings ι H hfix
  letI : Finite ((Ω ≃ₐ[K] Ω) ⧸ H) := Finite.of_injective f hf
  change 0 < Nat.card ((Ω ≃ₐ[K] Ω) ⧸ H) ∧ Nat.card ((Ω ≃ₐ[K] Ω) ⧸ H) ≤ _
  refine ⟨Nat.card_pos, (Nat.card_le_card_of_injective f hf).trans ?_⟩
  rw [Nat.card_eq_fintype_card, AlgHom.card K E Ω]

end Q473Plus.Cad
