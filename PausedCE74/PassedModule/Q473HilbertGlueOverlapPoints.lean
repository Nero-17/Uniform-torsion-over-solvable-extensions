import Q473HilbertGlueDoubleOverlap
namespace Q473Plus.Effect.Payload.FineHilbertRepresentation
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] {X Y T S : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    (H : FineHilbertRepresentation q) {p : X ⟶ Spec (.of K)}
    {t : T ⟶ Spec (.of K)} {s : S ⟶ Spec (.of K)}
theorem glueOverlapPoints473 (U : X.OpenCover.{0}) (families : ∀ i, H.Family (U.f i ≫ p))
    (g : X ⟶ Y) [IsIso g] (hg : ∀ i, U.f i ≫ g = H.maps U p families i)
    (i j : U.I₀) (v : T ⟶ U.X i) (w : T ⟶ U.X j)
    (hv : v ≫ U.f i ≫ p = t) (hw : w ≫ U.f j ≫ p = t)
    (b : S ⟶ T) (hb : b ≫ t = s)
    : H.pullClass473 (H.pullClass473 (families i) v hv) b hb =
        H.pullClass473 (H.pullClass473 (families j) w hw) b hb ↔
      (b ≫ v) ≫ U.f i = (b ≫ w) ≫ U.f j := by
  constructor
  · intro eq
    apply (cancel_mono g).mp
    have left := H.identityAtlasBase473 U families g hg i (b ≫ v)
      (by rw [Category.assoc, hv, hb] : (b ≫ v) ≫ U.f i ≫ p = s)
    have right := H.identityAtlasBase473 U families g hg j (b ≫ w)
      (by rw [Category.assoc, hw, hb] : (b ≫ w) ≫ U.f j ≫ p = s)
    rw [H.pullClass473_comp (families i) v hv b hb,
      H.pullClass473_comp (families j) w hw b hb] at eq
    exact left.symm.trans ((congrArg (fun A : H.Family s => (H.classify s A).val) eq).trans right)
  · exact H.glueDoubleOverlap473 U families g hg i j v w hv hw b hb
end Q473Plus.Effect.Payload.FineHilbertRepresentation
