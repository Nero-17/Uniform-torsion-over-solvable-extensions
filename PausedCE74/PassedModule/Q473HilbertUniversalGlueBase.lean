import Q473HilbertIdentityBase
namespace Q473Plus.Effect.Payload.FineHilbertRepresentation
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] {X Y T : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    (H : FineHilbertRepresentation q) {p : X ⟶ Spec (.of K)} {t : T ⟶ Spec (.of K)}

theorem universalGlueBase473 (U : X.OpenCover.{0}) (families : ∀ i, H.Family (U.f i ≫ p))
    (A : H.Family p) (hg : ∀ i, U.f i ≫ (H.classify p A).val = H.maps U p families i)
    (a : T ⟶ X) (ha : a ≫ p = t) (i : U.I₀) (v : T ⟶ U.X i) (hv : v ≫ U.f i = a) :
    H.pullClass473 A a ha = H.pullClass473 (families i) v
      (by rw [← Category.assoc, hv, ha] : v ≫ U.f i ≫ p = t) := by
  apply (H.classify t).injective
  apply Subtype.ext
  rw [H.pullClass473_val, H.identityAtlasBase473 U families (H.classify p A).val hg i v
    (by rw [← Category.assoc, hv, ha] : v ≫ U.f i ≫ p = t), hv]

theorem atlasArbitraryBase473 (U : X.OpenCover.{0}) (families : ∀ i, H.Family (U.f i ≫ p))
    (g : X ⟶ Y) (hg : ∀ i, U.f i ≫ g = H.maps U p families i) (i j : U.I₀)
    (v : T ⟶ U.X i) (w : T ⟶ U.X j) (hv : v ≫ U.f i ≫ p = t)
    (hw : w ≫ U.f j ≫ p = t) (e : v ≫ U.f i = w ≫ U.f j) :
    H.pullClass473 (families i) v hv = H.pullClass473 (families j) w hw := by
  apply (H.classify t).injective
  apply Subtype.ext
  rw [H.identityAtlasBase473 U families g hg i v hv,
    H.identityAtlasBase473 U families g hg j w hw, e]
end Q473Plus.Effect.Payload.FineHilbertRepresentation
