import Q473HilbertUniversalGlueBase
namespace Q473Plus.Effect.Payload.FineHilbertRepresentation
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] {X Y T S : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    (H : FineHilbertRepresentation q) {p : X ⟶ Spec (.of K)}
    {t : T ⟶ Spec (.of K)} {s : S ⟶ Spec (.of K)}
theorem glueDoubleOverlap473 (U : X.OpenCover.{0}) (families : ∀ i, H.Family (U.f i ≫ p))
    (g : X ⟶ Y) (hg : ∀ i, U.f i ≫ g = H.maps U p families i)
    (i j : U.I₀) (v : T ⟶ U.X i) (w : T ⟶ U.X j)
    (hv : v ≫ U.f i ≫ p = t) (hw : w ≫ U.f j ≫ p = t)
    (b : S ⟶ T) (hb : b ≫ t = s)
    (e : (b ≫ v) ≫ U.f i = (b ≫ w) ≫ U.f j) :
    H.pullClass473 (H.pullClass473 (families i) v hv) b hb =
      H.pullClass473 (H.pullClass473 (families j) w hw) b hb := by
  rw [H.pullClass473_comp (families i) v hv b hb,
    H.pullClass473_comp (families j) w hw b hb]
  exact H.atlasArbitraryBase473 U families g hg i j (b ≫ v) (b ≫ w)
    (by rw [Category.assoc, hv, hb] : (b ≫ v) ≫ U.f i ≫ p = s)
    (by rw [Category.assoc, hw, hb] : (b ≫ w) ≫ U.f j ≫ p = s) e
end Q473Plus.Effect.Payload.FineHilbertRepresentation
