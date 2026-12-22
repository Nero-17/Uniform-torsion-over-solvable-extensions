import Q473Plus.Effect.FrameImage
import Q473Plus.Effect.OrbitDescent
namespace Q473Plus.Effect.Atlas.Query
variable {K k I J R : Type} [Field K] [Field k] [Algebra K k]

theorem aut_elim (σ : k ≃ₐ[K] k) (x : I → k) (y : J → k) :
    σ ∘ Sum.elim x y = Sum.elim (σ ∘ x) (σ ∘ y) := by
  funext i; cases i <;> rfl

theorem conjugate (σ : k ≃ₐ[K] k) (c : R → k) (hc : ∀ r, σ (c r) = c r)
    (q : Query R I) (x : I → k) :
    holds c q (σ ∘ x) ↔ holds c q x := by
  induction q with
  | atom a => exact Test.conjugate σ c hc x a
  | imp a b ha hb => exact imp_congr (ha _) (hb _)
  | both a b ha hb => exact and_congr (ha _) (hb _)
  | all n a ha =>
    rw [holds, holds]
    constructor
    · intro H y
      exact (ha (Sum.elim y x)).mp (by rw [aut_elim];exact H _)
    · intro H y
      have e : σ ∘ (σ.symm ∘ y) = y := by ext; simp
      have h := (ha (Sum.elim (σ.symm ∘ y) x)).mpr (H _)
      rwa [aut_elim,e] at h
  | some n a ha =>
    rw [holds,holds]
    constructor
    · rintro ⟨y,hy⟩
      have e : σ ∘ (σ.symm ∘ y) = y := by ext; simp
      refine ⟨σ.symm ∘ y,(ha _).mp ?_⟩
      rwa [aut_elim,e]
    · rintro ⟨y,hy⟩
      exact ⟨σ ∘ y,by rw [← aut_elim]; exact (ha _).mpr hy⟩
end Q473Plus.Effect.Atlas.Query
