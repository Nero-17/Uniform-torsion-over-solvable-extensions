import Q473HilbertMarkedOverlap
import Q473HilbertChartGluedScale
import Q473HilbertLocalMarkedImage
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
variable {K L : Type} [Field K] [Field L] [Algebra K L] {X : Scheme.{0}}
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))

theorem hilbertScaleOnOverlap473 {n : ℕ} (i j : U.I₀)
    (z : markedPoints (U.f i ≫ p) L) (w : markedPoints (U.f j ≫ p) L)
    (t : Spec (.of L) ⟶ pullback (U.f i) (U.f j))
    (hz : t ≫ pullback.fst _ _ = z.val) (hw : t ≫ pullback.snd _ _ = w.val)
    (v : markedPoints p L → Fin n → L) (a : L) (x : Fin n → L)
    (hv : v (hilbertLocalMarkedImage473 U p i z) ≠ 0)
    (ha : x = a • v (hilbertLocalMarkedImage473 U p i z)) :
    x = a • v (hilbertLocalMarkedImage473 U p j w) ∧
      ∀ b : L, x = b • v (hilbertLocalMarkedImage473 U p j w) → a = b := by
  exact hilbertChartGluedScale473 U p i j z w
    (hilbertMarkedOverlap473 U p i j z w t hz hw) v a x hv ha

end Q473Plus.Effect.Payload
