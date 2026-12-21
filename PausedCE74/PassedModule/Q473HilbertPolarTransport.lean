import HilbertPolarDescent

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem hilbert_polar_transport473 {A B S D E : Scheme.{0}}
    (h : A ⟶ S) (k : B ⟶ S) (d : D ⟶ S) (e : E ⟶ S)
    [IsSeparated d] [IsSeparated e]
    (m : A ⟶ A) (n : B ⟶ B) [EffectiveEpi m] [EffectiveEpi n]
    (hm : m ≫ h = h) (hn : n ≫ k = k)
    [IsReduced (pullback m m)] [IsReduced (pullback n n)]
    (φ : A ⟶ D) (ψ : B ⟶ E) (hφ : φ ≫ d = h) (hψ : ψ ≫ e = k)
    (left : ∀ (L : Type) [Field L] [IsAlgClosed L]
      (x y : Spec (.of L) ⟶ A), x ≫ m = y ≫ m → x ≫ φ = y ≫ φ)
    (right : ∀ (L : Type) [Field L] [IsAlgClosed L]
      (x y : Spec (.of L) ⟶ B), x ≫ n = y ≫ n → x ≫ ψ = y ≫ ψ) :
    ∃ f : A ⟶ D, ∃ g : B ⟶ E,
      (m ≫ f = φ ∧ f ≫ d = h) ∧ (n ≫ g = ψ ∧ g ≫ e = k) ∧
      ∀ (a : A ⟶ B) (b : E ⟶ D), m ≫ a = a ≫ n →
        (a ≫ ψ ≫ b = φ ↔ a ≫ g ≫ b = f) := by
  obtain ⟨f, hf, _⟩ := hilbert_polar_descent h d m hm φ hφ left
  obtain ⟨g, hg, _⟩ := hilbert_polar_descent k e n hn ψ hψ right
  refine ⟨f, g, hf, hg, ?_⟩
  intro a b commute
  have transport : m ≫ a ≫ g ≫ b = a ≫ ψ ≫ b := by
    rw [← Category.assoc, commute, Category.assoc, ← Category.assoc n, hg.1]
  constructor
  · intro eq
    apply (cancel_epi m).mp
    rw [transport, eq, hf.1]
  · intro eq
    rw [← transport, eq, hf.1]

end Q473Plus.Effect.Payload
