import Q473HilbertMarkedPullback
import Q473HilbertMarkedOverlap
import Q473HilbertLocalMarkedImage
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
variable {K L : Type} [Field K] [Field L] [Algebra K L] {X : Scheme.{0}}
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))

theorem hilbertOverlapIff473 (i j : U.I₀)
    (z : markedPoints (U.f i ≫ p) L) (w : markedPoints (U.f j ≫ p) L) :
    hilbertLocalMarkedImage473 U p i z = hilbertLocalMarkedImage473 U p j w ↔
    ∃ t : Spec (.of L) ⟶ pullback (U.f i) (U.f j),
      t ≫ pullback.fst _ _ = z.val ∧ t ≫ pullback.snd _ _ = w.val := by
  refine ⟨hilbertMarkedPullback473 U p i j z w, ?_⟩
  rintro ⟨t, hz, hw⟩
  exact hilbertMarkedOverlap473 U p i j z w t hz hw

end Q473Plus.Effect.Payload
