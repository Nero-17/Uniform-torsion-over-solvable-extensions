import Q473HilbertUniversalGlueBase
namespace Q473Plus.Effect.Payload.FineHilbertRepresentation
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] {X Y : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    (H : FineHilbertRepresentation q) {p : X ⟶ Spec (.of K)}

theorem atlasPointOverlap473 (U : X.OpenCover.{0}) (families : ∀ i, H.Family (U.f i ≫ p))
    (g : X ⟶ Y) [Mono g] (hg : ∀ i, U.f i ≫ g = H.maps U p families i)
    {L : Type} [Field L] [Algebra K L] (i j : U.I₀)
    (v : Spec (.of L) ⟶ U.X i) (w : Spec (.of L) ⟶ U.X j)
    (hv : v ≫ U.f i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K L)))
    (hw : w ≫ U.f j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K L))) :
    H.pullClass473 (families i) v hv = H.pullClass473 (families j) w hw ↔
      v ≫ U.f i = w ≫ U.f j := by
  constructor
  · intro e
    apply (cancel_mono g).mp
    rw [← H.identityAtlasBase473 U families g hg i v hv,
        ← H.identityAtlasBase473 U families g hg j w hw, e]
  · exact H.atlasArbitraryBase473 U families g hg i j v w hv hw

end Q473Plus.Effect.Payload.FineHilbertRepresentation
