import HilbertSeedData
import HilbertCoordinateLift

namespace Q473Plus.Effect.Payload.FineHilbertRepresentation
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
set_option maxHeartbeats 7500000

theorem chartSeed {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n r : ℕ} (D : PresentationCode K n)
    (V : Scheme.{0} → Type) [∀ T, AddCommGroup (V T)] [∀ T, Module L (V T)]
    (sections : ∀ {T T' : Scheme.{0}}, (T ≅ T') → (V T' ≃ₗ[L] V T))
    (encode : ∀ T : Scheme.{0}, (T ⟶ E) → (T ⟶ Spec (.of L)) →
      (V T ≃ₗ[L] (Fin r → L)) → Fin n → L)
    (invariant : ∀ {T T' : Scheme.{0}} (e : T ≅ T') (s : T' ⟶ E)
      (t : T' ⟶ Spec (.of L)) (b : V T ≃ₗ[L] (Fin r → L)),
      encode T' s t ((sections e).trans b) = encode T (e.hom ≫ s) (e.hom ≫ t) b)
    (param : HilbertParameterCode U p L D.1)
    (g : X ⟶ Y) (restrict : ∀ i, U.f i ≫ g = H.maps U p families i)
    (frame : ∀ a : hilbertChartPoints U p L,
      V (pullback (pullback.snd u (H.maps U p families a.1)) a.2.val) ≃ₗ[L] (Fin r → L))
    (graph : ∀ a : hilbertChartPoints U p L,
      Joint.relation D.2.2.2 (id : K → K)
        (encode _ (pullback.fst (pullback.snd u (H.maps U p families a.1)) a.2.val ≫
            pullback.fst u (H.maps U p families a.1))
            (pullback.snd (pullback.snd u (H.maps U p families a.1)) a.2.val) (frame a))
        (param.localCode a)) :
    ∀ x : markedPoints p L,
      ∃ b : V (pullback u (x.val ≫ g)) ≃ₗ[L] (Fin r → L),
      Joint.relation D.2.2.2 (id : K → K)
        (encode _ (pullback.fst u (x.val ≫ g)) (pullback.snd u (x.val ≫ g)) b)
        (param.encode x) := by
  intro x
  obtain ⟨a, rfl⟩ := hilbert_chart_surjective U p L x
  obtain ⟨y,b,eq,hy⟩ := H.universalEvaluation u U p families V sections encode invariant frame a
  have hx : (chartImage U p a).val ≫ g = y.val := by
    change (a.2.val ≫ U.f a.1) ≫ g = y.val
    rw [Category.assoc, restrict, hy]
  rw [hx]
  refine ⟨b, ?_⟩
  rw [eq]
  exact graph a

end Q473Plus.Effect.Payload.FineHilbertRepresentation
