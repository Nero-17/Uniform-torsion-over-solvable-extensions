import Q473HilbertLocalMarkedImage
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
variable {K L : Type} [Field K] [Field L] [Algebra K L] {X : Scheme.{0}}
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))

theorem hilbertMarkedPullback473 (i j : U.I₀)
    (z : markedPoints (U.f i ≫ p) L) (w : markedPoints (U.f j ≫ p) L)
    (h : hilbertLocalMarkedImage473 U p i z = hilbertLocalMarkedImage473 U p j w) :
    ∃ t : Spec (.of L) ⟶ pullback (U.f i) (U.f j),
      t ≫ pullback.fst _ _ = z.val ∧ t ≫ pullback.snd _ _ = w.val := by
  have eq : z.val ≫ U.f i = w.val ≫ U.f j := congrArg Subtype.val h
  exact ⟨pullback.lift z.val w.val eq, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

end Q473Plus.Effect.Payload
