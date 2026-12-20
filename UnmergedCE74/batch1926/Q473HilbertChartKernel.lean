import HilbertUniversalClass

namespace Q473Plus.Effect.Payload.FineHilbertRepresentation
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    (H : FineHilbertRepresentation q) (U : X.OpenCover.{0})
    (p : X ⟶ Spec (.of K)) (families : ∀ i, H.Family (U.f i ≫ p))

theorem chartKernel473 (a b : hilbertChartPoints U p L) :
    hilbertLocalValue U p q (H.maps U p families) (H.maps_base U p families) a =
      hilbertLocalValue U p q (H.maps U p families) (H.maps_base U p families) b ↔
    H.fibre (families a.1) a.2 = H.fibre (families b.1) b.2 := by
  constructor
  · intro e
    rw [← H.universalFamily473_chart U p families a,
      ← H.universalFamily473_chart U p families b, e]
  · intro e
    rw [← H.universalFamily473_chart U p families a,
      ← H.universalFamily473_chart U p families b] at e
    exact (H.universalFamily473_fibre _).symm.trans
      ((congrArg (H.classify _) e).trans (H.universalFamily473_fibre _))

theorem chartImage473 (y : markedPoints q L) :
    y ∈ Set.range (hilbertLocalValue U p q (H.maps U p families)
      (H.maps_base U p families) : hilbertChartPoints U p L → markedPoints q L) ↔
    ∃ a : hilbertChartPoints U p L,
      H.fibre (families a.1) a.2 = H.fibre H.universalFamily473 y := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, (H.universalFamily473_chart U p families a).symm⟩
  · rintro ⟨a, e⟩
    refine ⟨a, ?_⟩
    rw [← H.universalFamily473_chart U p families a] at e
    exact (H.universalFamily473_fibre _).symm.trans
      ((congrArg (H.classify _) e).trans (H.universalFamily473_fibre _))

end Q473Plus.Effect.Payload.FineHilbertRepresentation
