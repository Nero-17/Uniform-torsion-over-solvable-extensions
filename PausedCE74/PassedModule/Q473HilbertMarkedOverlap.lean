import Q473HilbertLocalMarkedImage
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
variable {K L : Type} [Field K] [Field L] [Algebra K L] {X : Scheme.{0}}
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))

theorem hilbertMarkedOverlap473 (i j : U.I₀)
    (z : markedPoints (U.f i ≫ p) L) (w : markedPoints (U.f j ≫ p) L)
    (t : Spec (.of L) ⟶ pullback (U.f i) (U.f j))
    (hz : t ≫ pullback.fst _ _ = z.val) (hw : t ≫ pullback.snd _ _ = w.val) :
    hilbertLocalMarkedImage473 U p i z = hilbertLocalMarkedImage473 U p j w := by
  apply Subtype.ext
  change z.val ≫ U.f i = w.val ≫ U.f j
  rw [← hz, ← hw, Category.assoc, Category.assoc, pullback.condition]

end Q473Plus.Effect.Payload
