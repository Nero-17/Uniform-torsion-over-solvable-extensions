import Q473HilbertPullClass
import HilbertEmbeddedCones
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas
theorem globalFibre473 {K : Type} [Field K] {X Y : Scheme.{0}}
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) {q : Y ⟶ Spec (.of K)}
    (H : FineHilbertRepresentation q) (families : ∀ i, H.Family (U.f i ≫ p))
    (A : H.Family p) (res : ∀ i, H.pullClass473 A (U.f i) rfl = families i)
    {L : Type} [Field L] [Algebra K L] (a : hilbertChartPoints U p L) :
    H.fibre A (chartImage U p a) = H.fibre (families a.1) a.2 := by
  apply (H.classify _).injective
  apply Subtype.ext
  rw [H.naturality, H.naturality, ← res a.1, H.pullClass473_val]
  exact Category.assoc a.2.val (U.f a.1) (H.classify p A).val

theorem HilbertEmbeddedCones.globalGraph473 {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} {H : FineHilbertRepresentation q}
    {u : E ⟶ Y} {U : X.OpenCover.{0}} {p : X ⟶ Spec (.of K)}
    {families : ∀ i, H.Family (U.f i ≫ p)}
    {n r : ℕ} {valid : Query K (Fin n)} {orbit : Query K (Fin n ⊕ Fin n)}
    {D : PresentationCode K n}
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)
    (A : H.Family p) (res : ∀ i, H.pullClass473 A (U.f i) rfl = families i)
    (a : hilbertChartPoints U p L) :
    ∃ b, Joint.relation D.2.2.2 (id : K → K)
      (HilbertConeEncode.f (w.cones (H.classify _ (H.fibre A (chartImage U p a))))
        w.code (w.framed _) b)
      ((HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode a) := by
  rw [globalFibre473 U p H families A res a]
  exact w.graph a

end Q473Plus.Effect.Payload
