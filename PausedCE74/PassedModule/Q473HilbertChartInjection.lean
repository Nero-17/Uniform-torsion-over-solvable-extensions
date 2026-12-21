import Q473HilbertLocalMarkedImage
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
variable {K L : Type} [Field K] [Field L] [Algebra K L] {X : Scheme.{0}}
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))

theorem hilbertChartInjection473 (i : U.I₀) :
    Function.Injective (fun z : markedPoints (U.f i ≫ p) L =>
      hilbertLocalMarkedImage473 U p i z) := by
  intro z w h
  apply Subtype.ext
  apply (cancel_mono (U.f i)).mp
  exact congrArg Subtype.val h

end Q473Plus.Effect.Payload
