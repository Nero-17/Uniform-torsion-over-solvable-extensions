import HilbertUniversalPull
import HilbertRecognize

namespace Q473Plus.Effect.Payload.FineHilbertRepresentation
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

set_option maxHeartbeats 1000000

/-- Evaluate a chart in its own frame. The section space is transported
contravariantly, while both structural maps are transported covariantly. -/
theorem universalEvaluation {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} {W : Type} [AddCommGroup W] [Module L W]
    (V : Scheme.{0} → Type) [∀ T, AddCommGroup (V T)] [∀ T, Module L (V T)]
    (sections : ∀ {T T' : Scheme.{0}}, (T ≅ T') → (V T' ≃ₗ[L] V T))
    (encode : ∀ T : Scheme.{0}, (T ⟶ E) → (T ⟶ Spec (.of L)) →
      (V T ≃ₗ[L] W) → Fin n → L)
    (invariant : ∀ {T T' : Scheme.{0}} (e : T ≅ T') (r : T' ⟶ E)
      (s : T' ⟶ Spec (.of L)) (b : V T ≃ₗ[L] W),
      encode T' r s ((sections e).trans b) = encode T (e.hom ≫ r) (e.hom ≫ s) b)
    (frame : ∀ a : hilbertChartPoints U p L,
      V (pullback (pullback.snd u (H.maps U p families a.1)) a.2.val) ≃ₗ[L] W) :
    ∀ a : hilbertChartPoints U p L,
      ∃ (y : markedPoints q L) (b : V (pullback u y.val) ≃ₗ[L] W),
        encode _ (pullback.fst u y.val) (pullback.snd u y.val) b =
          encode _ (pullback.fst (pullback.snd u (H.maps U p families a.1)) a.2.val ≫
            pullback.fst u (H.maps U p families a.1))
            (pullback.snd (pullback.snd u (H.maps U p families a.1)) a.2.val) (frame a) ∧
        a.2.val ≫ H.maps U p families a.1 = y.val := by
  intro a
  obtain ⟨e, h₁, h₂⟩ := H.universalChartFibre u U p families a
  refine ⟨H.classify _ (H.fibre (families a.1) a.2), (sections e).trans (frame a),
    ?_, (H.naturality (families a.1) a.2).symm⟩
  rw [invariant e, h₁, h₂]

end Q473Plus.Effect.Payload.FineHilbertRepresentation
