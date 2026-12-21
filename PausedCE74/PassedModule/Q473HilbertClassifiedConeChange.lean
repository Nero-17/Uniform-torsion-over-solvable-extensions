import Q473HilbertGlueOverlapPoints
import Q473HilbertGlobalFibre
namespace Q473Plus.Effect.Payload.FineHilbertRepresentation
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] {X Y T S : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    (H : FineHilbertRepresentation q) {p : X ⟶ Spec (.of K)}
    {t : T ⟶ Spec (.of K)} {s : S ⟶ Spec (.of K)}
theorem classifiedOverlap473 (U : X.OpenCover.{0}) (families : ∀ i, H.Family (U.f i ≫ p))
    (g : X ⟶ Y) [IsIso g] (hg : ∀ i, U.f i ≫ g = H.maps U p families i)
    (i j : U.I₀) (v : T ⟶ U.X i) (w : T ⟶ U.X j)
    (hv : v ≫ U.f i ≫ p = t) (hw : w ≫ U.f j ≫ p = t)
    (b : S ⟶ T) (hb : b ≫ t = s)
    : H.classify s (H.pullClass473 (H.pullClass473 (families i) v hv) b hb) =
      H.classify s (H.pullClass473 (H.pullClass473 (families j) w hw) b hb) ↔
      (b ≫ v) ≫ U.f i = (b ≫ w) ≫ U.f j := by
  rw [(H.classify s).injective.eq_iff]
  exact H.glueOverlapPoints473 U families g hg i j v w hv hw b hb
end Q473Plus.Effect.Payload.FineHilbertRepresentation

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas
theorem HilbertEmbeddedCones.classifiedChange473 {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} {H : FineHilbertRepresentation q}
    {u : E ⟶ Y} {U : X.OpenCover.{0}} {p : X ⟶ Spec (.of K)}
    {families : ∀ i, H.Family (U.f i ≫ p)}
    {n r : ℕ} {valid : Query K (Fin n)} {orbit : Query K (Fin n ⊕ Fin n)}
    {D : PresentationCode K n}
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)
    (A : H.Family p) [IsIso (H.classify p A).val]
    (res : ∀ i, H.pullClass473 A (U.f i) rfl = families i)
    (a c : hilbertChartPoints U p L) :
    (H.classify _ (H.fibre (families a.1) a.2) =
      H.classify _ (H.fibre (families c.1) c.2) ↔ chartImage U p a = chartImage U p c) ∧
    (chartImage U p a = chartImage U p c →
      ∃ b, Joint.relation D.2.2.2 (id : K → K)
        (HilbertConeEncode.f (w.cones (H.classify _ (H.fibre (families a.1) a.2)))
          w.code (w.framed _) b)
        ((HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode c)) := by
  rw [← globalFibre473 U p H families A res a, ← globalFibre473 U p H families A res c]
  constructor
  · constructor
    · intro h
      apply Subtype.ext
      apply (cancel_mono (H.classify p A).val).mp
      rw [← H.naturality, ← H.naturality, h]
    · intro h
      rw [h]
  · intro h
    rw [h]
    exact w.globalGraph473 A res c
end Q473Plus.Effect.Payload

