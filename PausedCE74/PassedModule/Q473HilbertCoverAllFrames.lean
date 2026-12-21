import HilbertEmbeddedCones
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
section
variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    {H : FineHilbertRepresentation q} {u : E ⟶ Y} {U : X.OpenCover.{0}}
    {p : X ⟶ Spec (.of K)} {families : ∀ i, H.Family (U.f i ≫ p)}
    {n r : ℕ} {valid : Query K (Fin n)} {orbit : Query K (Fin n ⊕ Fin n)}
    {D : PresentationCode K n}
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)

theorem HilbertEmbeddedCones.coverAllFrames473
    (stable : ∀ (x z : Fin n → L) (t : Fin D.1 → L), Joint.relation D.2.2.2 (id : K → K) x t →
      Query.holds (id : K → K) orbit (Sum.elim x z) →
      Joint.relation D.2.2.2 (id : K → K) z t)
    (x : markedPoints p L) :
    ∃ a : hilbertChartPoints U p L, chartImage U p a = x ∧
      ∀ b : (Fin r → L) ≃ₗ[L] (Fin r → L),
        let y := H.classify _ (H.fibre (families a.1) a.2)
        let z := HilbertConeEncode.f (w.cones y) w.code (w.framed y) b
        Query.holds (id : K → K) valid z ∧
          Joint.relation D.2.2.2 (id : K → K) z
            ((HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode a) := by
  obtain ⟨i,v,hv⟩ := hilbert_lift_field_point U x.val
  have base : v ≫ U.f i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    rw [← Category.assoc,hv,x.property]
  let a : hilbertChartPoints U p L := ⟨i,v,base⟩
  refine ⟨a,Subtype.ext hv,?_⟩
  intro b
  let y := H.classify _ (H.fibre (families a.1) a.2)
  let f := HilbertConeEncode.f (w.cones y) w.code (w.framed y)
  let act : HilbertFrameAction (id : K → K) orbit f :=
    ⟨w.I,w.arity,w.cones y,w.admissible,w.code,
      HilbertConeEncode.rep (w.cones y) w.code (w.framed y),w.test⟩
  obtain ⟨c,hc⟩ := w.graph a
  exact ⟨w.legal ⟨_,w.framed y b⟩,stable _ _ _ hc (act.action.1 c b)⟩

#print axioms HilbertEmbeddedCones.coverAllFrames473
end
end Q473Plus.Effect.Payload
