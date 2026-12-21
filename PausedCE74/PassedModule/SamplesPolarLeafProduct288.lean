import Mathlib
namespace Q473Plus.Effect.Payload

theorem polarLeafProduct288 {M A : Type*} [Field M] [CommRing A] [Algebra M A] {a : ℕ}
    (P : (Fin a → M) → Prop) (c : Fin a → A)
    (realize : ∀ y, P y → ∃ φ : A →ₐ[M] M, ∀ i, φ (c i) = y i) :
    (∀ (m : ℕ) (s : Fin m → Fin a → M), (∀ k, P (s k)) →
      ∃ φ : Fin m → (A →ₐ[M] M), ∀ k i, φ k (c i) = s k i) ∧
    ((∀ φ : A →ₐ[M] M, P (fun i => φ (c i))) →
      ∀ (m : ℕ) (s : Fin m → Fin a → M), (∀ k, P (s k)) ↔
          ∃ φ : Fin m → (A →ₐ[M] M), ∀ k i, φ k (c i) = s k i) := by
  have forward : ∀ (m : ℕ) (s : Fin m → Fin a → M), (∀ k, P (s k)) →
      ∃ φ : Fin m → (A →ₐ[M] M), ∀ k i, φ k (c i) = s k i := by
    intro m s hs
    choose φ hφ using fun k => realize (s k) (hs k)
    exact ⟨φ, hφ⟩
  refine ⟨forward, ?_⟩
  intro sound m s
  refine ⟨forward m s, ?_⟩
  rintro ⟨φ, hφ⟩ k
  have h : (fun i => φ k (c i)) = s k := funext (hφ k)
  rw [← h]
  exact sound (φ k)

#print axioms polarLeafProduct288
end Q473Plus.Effect.Payload
