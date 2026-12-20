import HilbertUniversalEval
import HilbertFrameAction

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

/-- Evaluate two local frames against a common fibre of the source family.
No agreement of maps to a classifying scheme is assumed. -/
theorem hilbert_real24_transition {K L R : Type} [Field K] [Field L] [Algebra K L]
    {X E : Scheme.{0}} (u : E ⟶ X) (U : X.OpenCover.{0})
    {n r : ℕ} (c : R → K) (orbit : Query R (Fin n ⊕ Fin n))
    (V : Scheme.{0} → Type) [∀ T, AddCommGroup (V T)] [∀ T, Module L (V T)]
    (sections : ∀ {T T' : Scheme.{0}}, (T ≅ T') → (V T' ≃ₗ[L] V T))
    (encode : ∀ T : Scheme.{0}, (T ⟶ E) → (T ⟶ Spec (.of L)) →
      (V T ≃ₗ[L] (Fin r → L)) → Fin n → L)
    (invariant : ∀ {T T' : Scheme.{0}} (e : T ≅ T') (a : T' ⟶ E)
      (s : T' ⟶ Spec (.of L)) (b : V T ≃ₗ[L] (Fin r → L)),
      encode T' a s ((sections e).trans b) = encode T (e.hom ≫ a) (e.hom ≫ s) b)
    (act : ∀ x : Spec (.of L) ⟶ X,
      HilbertFrameAction c orbit (encode _ (pullback.fst u x) (pullback.snd u x)))
    (i j : U.I₀) (x : Spec (.of L) ⟶ U.X i) (y : Spec (.of L) ⟶ U.X j)
    (same : x ≫ U.f i = y ≫ U.f j)
    (b : V (pullback (pullback.snd u (U.f i)) x) ≃ₗ[L] (Fin r → L))
    (d : V (pullback (pullback.snd u (U.f j)) y) ≃ₗ[L] (Fin r → L)) :
    Query.holds c orbit (Sum.elim
      (encode _ (pullback.fst (pullback.snd u (U.f i)) x ≫ pullback.fst u (U.f i))
        (pullback.snd (pullback.snd u (U.f i)) x) b)
      (encode _ (pullback.fst (pullback.snd u (U.f j)) y ≫ pullback.fst u (U.f j))
        (pullback.snd (pullback.snd u (U.f j)) y) d)) := by
  have eval : ∀ (k : U.I₀) (z : Spec (.of L) ⟶ U.X k)
      (a : V (pullback (pullback.snd u (U.f k)) z) ≃ₗ[L] (Fin r → L)),
      ∃ w : V (pullback u (z ≫ U.f k)) ≃ₗ[L] (Fin r → L),
        encode _ (pullback.fst u (z ≫ U.f k)) (pullback.snd u (z ≫ U.f k)) w =
          encode _ (pullback.fst (pullback.snd u (U.f k)) z ≫ pullback.fst u (U.f k))
            (pullback.snd (pullback.snd u (U.f k)) z) a := by
    intro k z a
    obtain ⟨e, h₁, h₂⟩ := FineHilbertRepresentation.universalPull u (U.f k) z _ rfl
    refine ⟨(sections e).trans a, ?_⟩
    rw [invariant e, h₁, h₂]
  have left := eval i x b
  rw [same] at left
  obtain ⟨a, ha⟩ := left
  obtain ⟨w, hw⟩ := eval j y d
  rw [← ha, ← hw]
  exact (act (y ≫ U.f j)).action.1 a w

end Q473Plus.Effect.Payload
