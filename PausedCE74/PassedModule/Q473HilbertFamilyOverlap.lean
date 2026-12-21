import Q473HilbertFamilyAlong
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.Payload.FineHilbertRepresentation
variable {K : Type} [Field K] {X Y T S : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    (H : FineHilbertRepresentation q)


theorem atlasOverlap473 (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p)) (F : H.Family p)
    (glued : ∀ i, H.familyAlong473 F (U.f i) = families i)
    (i j : U.I₀) (a : T ⟶ U.X i) (b : T ⟶ U.X j) (hab : a ≫ U.f i = b ≫ U.f j) :
    (H.classify _ (H.familyAlong473 (families i) a)).val =
      (H.classify _ (H.familyAlong473 (families j) b)).val := by
  rw [← glued i, ← glued j, H.alongTwice473, H.alongTwice473,
    H.classifyAlong473, H.classifyAlong473, hab]

theorem atlasFibreOverlap473 (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p)) (F : H.Family p)
    (glued : ∀ i, H.familyAlong473 F (U.f i) = families i)
    {L : Type} [Field L] [Algebra K L] (i j : U.I₀)
    (a : markedPoints (U.f i ≫ p) L) (b : markedPoints (U.f j ≫ p) L)
    (hab : a.val ≫ U.f i = b.val ≫ U.f j) :
    H.fibre (families i) a = H.fibre (families j) b := by
  apply (H.classify _).injective
  apply Subtype.ext
  rw [H.naturality, H.naturality, ← H.classifyAlong473 (families i) a.val, ← H.classifyAlong473 (families j) b.val]
  exact H.atlasOverlap473 U p families F glued i j a.val b.val hab
end Q473Plus.Effect.Payload.FineHilbertRepresentation
