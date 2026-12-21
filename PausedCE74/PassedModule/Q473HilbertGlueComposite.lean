import Q473HilbertUniversalGlueBase
namespace Q473Plus.Effect.Payload.FineHilbertRepresentation
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] {X Y T S : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    (H : FineHilbertRepresentation q) {p : X ⟶ Spec (.of K)}
    {t : T ⟶ Spec (.of K)} {s : S ⟶ Spec (.of K)}
theorem glueComposite473 (U : X.OpenCover.{0}) (families : ∀ i, H.Family (U.f i ≫ p))
    (A : H.Family p) (hg : ∀ i, U.f i ≫ (H.classify p A).val = H.maps U p families i)
    (a : T ⟶ X) (ha : a ≫ p = t) (i : U.I₀) (v : T ⟶ U.X i) (hv : v ≫ U.f i = a)
    (b : S ⟶ T) (hb : b ≫ t = s) :
    H.pullClass473 (H.pullClass473 A a ha) b hb =
      H.pullClass473 (families i) (b ≫ v)
        (by rw [Category.assoc, ← Category.assoc v, hv, ha, hb] :
          (b ≫ v) ≫ U.f i ≫ p = s) := by
  rw [H.pullClass473_comp A a ha b hb]
  exact H.universalGlueBase473 U families A hg (b ≫ a)
    (by rw [Category.assoc, ha, hb] : (b ≫ a) ≫ p = s) i (b ≫ v)
    (by rw [Category.assoc, hv])
end Q473Plus.Effect.Payload.FineHilbertRepresentation
