import HilbertFineMap
import HilbertOverlap

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem FineHilbertRepresentation.coneGlue {K : Type} [Field K]
    {X Y : Scheme.{0}} [IsIntegral X] {q : Y ⟶ Spec (.of K)} [IsSeparated q]
    (H : FineHilbertRepresentation q) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    (agree : ∀ i j, ∀ (F : Type) [Field F] [IsAlgClosed F]
      (x : Spec (.of F) ⟶ pullback (U.f i) (U.f j)),
      x ≫ pullback.fst (U.f i) (U.f j) ≫ H.maps U p families i =
      x ≫ pullback.snd (U.f i) (U.f j) ≫ H.maps U p families j) :
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p := by
  have compat : ∀ i j, pullback.fst (U.f i) (U.f j) ≫ H.maps U p families i =
      pullback.snd (U.f i) (U.f j) ≫ H.maps U p families j := by
    intro i j
    letI := hilbert_overlap_reduced U i j
    refine hilbertPointEquality q _ _ ?_ (agree i j)
    rw [Category.assoc, Category.assoc, H.maps_base, H.maps_base, ← Category.assoc,
      pullback.condition, Category.assoc]
  obtain ⟨g,⟨restrict,hg⟩,_⟩ := hilbert_glue_over U p q (H.maps U p families)
    compat (H.maps_base U p families)
  exact ⟨g,restrict,hg⟩

end Q473Plus.Effect.Payload
