import Q473HilbertMultipleTransport
import Q473HilbertPolarTransport

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem polar_multiple_overlap473 {A B S : Scheme.{0}} {h : A ⟶ S} {k : B ⟶ S}
    (a : pullback h h ⟶ A) (ha : a ≫ h = pullback.fst h h ≫ h)
    (e : S ⟶ A) (he : e ≫ h = 𝟙 S)
    (b : pullback k k ⟶ B) (hb : b ≫ k = pullback.fst k k ≫ k)
    (z : S ⟶ B) (hz : z ≫ k = 𝟙 S)
    (f : A ⟶ B) (hf : f ≫ k = h)
    (zero : e ≫ f = z)
    (add : ∀ x y : Point h h,
      (sum a ha x y).val ≫ f =
        (sum b hb ⟨x.val ≫ f, by rw [Category.assoc, hf, x.property]⟩
          ⟨y.val ≫ f, by rw [Category.assoc, hf, y.property]⟩).val)
    (N : ℕ) {D E : Scheme.{0}} (d : D ⟶ S) (r : E ⟶ S)
    [IsSeparated d] [IsSeparated r]
    [EffectiveEpi (multiplication a ha e he (2*N)).val]
    [EffectiveEpi (multiplication b hb z hz (2*N)).val]
    [IsReduced (pullback (multiplication a ha e he (2*N)).val (multiplication a ha e he (2*N)).val)]
    [IsReduced (pullback (multiplication b hb z hz (2*N)).val (multiplication b hb z hz (2*N)).val)]
    (φ : A ⟶ D) (ψ : B ⟶ E) (hφ : φ ≫ d = h) (hψ : ψ ≫ r = k)
    (left : ∀ (L : Type) [Field L] [IsAlgClosed L]
      (x y : Spec (.of L) ⟶ A), x ≫ (multiplication a ha e he (2*N)).val =
        y ≫ (multiplication a ha e he (2*N)).val → x ≫ φ = y ≫ φ)
    (right : ∀ (L : Type) [Field L] [IsAlgClosed L]
      (x y : Spec (.of L) ⟶ B), x ≫ (multiplication b hb z hz (2*N)).val =
        y ≫ (multiplication b hb z hz (2*N)).val → x ≫ ψ = y ≫ ψ)
    (dual : E ⟶ D) (hyper : f ≫ ψ ≫ dual = φ) :
    ∃ i : A ⟶ D, ∃ j : B ⟶ E,
      ((multiplication a ha e he (2*N)).val ≫ i = φ ∧ i ≫ d = h) ∧
      ((multiplication b hb z hz (2*N)).val ≫ j = ψ ∧ j ≫ r = k) ∧
      f ≫ j ≫ dual = i := by
  obtain ⟨i, j, hi, hj, transport⟩ := hilbert_polar_transport473 h k d r
    (multiplication a ha e he (2*N)).val (multiplication b hb z hz (2*N)).val
    (multiplication a ha e he (2*N)).property (multiplication b hb z hz (2*N)).property
    φ ψ hφ hψ left right
  exact ⟨i, j, hi, hj, (transport f dual
    (multiple_transport473 a ha e he b hb z hz f hf zero add (2*N))).mp hyper⟩
end Q473Plus.Effect.Payload.HilbertGroup
