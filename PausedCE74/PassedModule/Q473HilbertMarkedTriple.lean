import Q473HilbertOverlapUnique
import Q473HilbertLocalMarkedImage
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
variable {K L : Type} [Field K] [Field L] [Algebra K L] {X : Scheme.{0}}
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))

theorem hilbertMarkedTriple473 (i j k : U.I₀)
    (z : markedPoints (U.f i ≫ p) L) (w : markedPoints (U.f j ≫ p) L)
    (y : markedPoints (U.f k ≫ p) L)
    (t₁ : Spec (.of L) ⟶ pullback (U.f i) (U.f j))
    (t₂ : Spec (.of L) ⟶ pullback (U.f j) (U.f k))
    (hz : t₁ ≫ pullback.fst _ _ = z.val) (hw₁ : t₁ ≫ pullback.snd _ _ = w.val)
    (hw₂ : t₂ ≫ pullback.fst _ _ = w.val) (hy : t₂ ≫ pullback.snd _ _ = y.val) :
    ∃! t : Spec (.of L) ⟶ pullback (U.f i) (U.f k),
      t ≫ pullback.fst _ _ = z.val ∧ t ≫ pullback.snd _ _ = y.val := by
  have hij := hilbertMarkedOverlap473 U p i j z w t₁ hz hw₁
  have hjk := hilbertMarkedOverlap473 U p j k w y t₂ hw₂ hy
  exact hilbertOverlapUnique473 U p i k z y (hij.trans hjk)

end Q473Plus.Effect.Payload
