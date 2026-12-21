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

def HilbertEmbeddedCones.reached473
    (s : ∀ i, Set (w.arity i → Fin r → L)) : Prop :=
  ∃ (y : markedPoints q L) (a : (Fin r → L) ≃ₗ[L] (Fin r → L)),
    hilbertPush (fun v => a v) (w.cones y) = s

theorem HilbertEmbeddedCones.reached_admissible473
    (s : ∀ i, Set (w.arity i → Fin r → L)) (hs : w.reached473 s) : w.admissible s := by
  obtain ⟨y,a,rfl⟩ := hs
  exact w.framed y a

noncomputable def HilbertEmbeddedCones.reachedCode473 : {s // w.reached473 s} ↪ (Fin n → L) where
  toFun s := w.code ⟨s.val, w.reached_admissible473 _ s.property⟩
  inj' := by
    intro a b h
    exact Subtype.ext (congrArg (fun z : {s // w.admissible s} => z.val) (w.code.injective h))

theorem HilbertEmbeddedCones.reachedFramed473
    (y : markedPoints q L) (a : (Fin r → L) ≃ₗ[L] (Fin r → L)) :
    w.reached473 (hilbertPush (fun v => a v) (w.cones y)) := ⟨y,a,rfl⟩

theorem HilbertEmbeddedCones.reachedLegal473 (s : {s // w.reached473 s}) :
    Query.holds (id : K → K) valid (w.reachedCode473 s) :=
  w.legal ⟨s.val, w.reached_admissible473 _ s.property⟩

theorem HilbertEmbeddedCones.reachedGraph473 (a : hilbertChartPoints U p L) :
    ∃ b, Joint.relation D.2.2.2 (id : K → K)
      (HilbertConeEncode.f (w.cones (H.classify _ (H.fibre (families a.1) a.2)))
        w.reachedCode473 (w.reachedFramed473 _) b)
      ((HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode a) := by
  obtain ⟨b,hb⟩ := w.graph a
  exact ⟨b,hb⟩

end
end Q473Plus.Effect.Payload

