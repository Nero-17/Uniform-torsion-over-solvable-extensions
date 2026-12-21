import Q473HilbertOverlapUnique
import Q473HilbertLocalMarkedImage
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
variable {K L : Type} [Field K] [Field L] [Algebra K L] {X : Scheme.{0}}
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))

theorem hilbertOverlapBase473 (i j : U.I₀)
    (z : markedPoints (U.f i ≫ p) L) (w : markedPoints (U.f j ≫ p) L)
    (h : hilbertLocalMarkedImage473 U p i z = hilbertLocalMarkedImage473 U p j w) :
    ∃! t : markedPoints (pullback.fst (U.f i) (U.f j) ≫ U.f i ≫ p) L,
      t.val ≫ pullback.fst _ _ = z.val ∧ t.val ≫ pullback.snd _ _ = w.val := by
  obtain ⟨t, ht, unique⟩ := hilbertOverlapUnique473 U p i j z w h
  have base : t ≫ pullback.fst (U.f i) (U.f j) ≫ U.f i ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    rw [← Category.assoc, ht.1]
    exact z.property
  exact ⟨⟨t, base⟩, ht, fun s hs => Subtype.ext (unique s.val hs)⟩

end Q473Plus.Effect.Payload
