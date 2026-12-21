import L12

namespace Q473Plus.Audit.P12
open Q473Plus.Audit.L12

variable {G Γ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Γ] [TopologicalSpace Γ]

theorem pullback_coset {m : ℕ} [TopologicalSpace (Equiv.Perm (Fin m))]
    (f : Γ →* G) (hf : Continuous f)
    (H : Subgroup G) (ho : IsOpen (H : Set G)) (e : (G ⧸ H) ≃ Fin m) :
    Continuous ((cosetRep H e).comp f) ∧
    ∀ x : Γ, x ∈ H.comap f ↔
      ((cosetRep H e).comp f) x (e (QuotientGroup.mk 1)) =
        e (QuotientGroup.mk 1) := by
  refine ⟨(continuous_cosetRep H ho e).comp hf, ?_⟩
  intro x
  change f x ∈ H ↔ e (f x • e.symm (e (QuotientGroup.mk 1))) = e (QuotientGroup.mk 1)
  rw [Equiv.symm_apply_apply, e.injective.eq_iff]
  change f x ∈ H ↔ (QuotientGroup.mk (f x * 1) : G ⧸ H) = QuotientGroup.mk 1
  rw [eq_comm, QuotientGroup.eq]
  simp

end Q473Plus.Audit.P12
