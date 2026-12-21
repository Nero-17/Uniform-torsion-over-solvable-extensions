import Q473HilbertOverlapIff
import Q473HilbertLocalMarkedImage
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
variable {K L : Type} [Field K] [Field L] [Algebra K L] {X : Scheme.{0}}
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))

theorem hilbertOverlapUnique473 (i j : U.I₀)
    (z : markedPoints (U.f i ≫ p) L) (w : markedPoints (U.f j ≫ p) L)
    (h : hilbertLocalMarkedImage473 U p i z = hilbertLocalMarkedImage473 U p j w) :
    ∃! t : Spec (.of L) ⟶ pullback (U.f i) (U.f j),
      t ≫ pullback.fst _ _ = z.val ∧ t ≫ pullback.snd _ _ = w.val := by
  obtain ⟨t, ht, ht'⟩ := (hilbertOverlapIff473 U p i j z w).mp h
  refine ⟨t, ⟨ht, ht'⟩, ?_⟩
  intro s hs
  apply pullback.hom_ext
  · exact hs.1.trans ht.symm
  · exact hs.2.trans ht'.symm

end Q473Plus.Effect.Payload
