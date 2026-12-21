import Q473HilbertMatrixGraphFields
import Q473HilbertActualClassifies
import Q473HilbertReachedFrames
import Q473HilbertActualGraphComparison
import Q473HilbertCheckedActualGraph
import Q473HilbertChartSample

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags Q473Plus.Effect.FiniteProof.Extend19
set_option maxHeartbeats 7500000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y Z : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    {H : FineHilbertRepresentation q} {u : Z ⟶ Y} {U : X.OpenCover.{0}}
    {p : X ⟶ Spec (.of K)} {families : ∀ i, H.Family (U.f i ≫ p)}
    {n r : ℕ} {valid : Query K (Fin n)} {orbit : Query K (Fin n ⊕ Fin n)}
    {D : PresentationCode K n}

theorem HilbertEmbeddedCones.reachedClassifies473
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)
    (matrix : ∀ (x : Fin n → L) (t : Fin D.1 → L),
      Joint.relation D.2.2.2 (id : K → K) x t ↔
      ∃ a : hilbertChartPoints U p L,
        (HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode a = t ∧
        ∃ A B : Matrix (Fin r) (Fin r) L, A * B = 1 ∧ B * A = 1 ∧
          hilbertConeTransport (hilbertFrameCode w.code) A
            (HilbertConeEncode.f (w.cones (H.classify _ (H.fibre (families a.1) a.2)))
              w.code (w.framed _) (LinearEquiv.refl L _)) x)
    (separate : ∀ a b : hilbertChartPoints U p L,
      chartImage U p a = chartImage U p b ↔
      H.classify _ (H.fibre (families a.1) a.2) = H.classify _ (H.fibre (families b.1) b.2))
    (codes : ∀ x : Fin n → L, Query.holds (id : K → K) valid x →
      ∃ s, w.reachedCode473 s = x)
    (surj : Function.Surjective (fun a : hilbertChartPoints U p L =>
      H.classify _ (H.fibre (families a.1) a.2)))
    (legal : ∀ y : markedPoints p L, D.2.2.1.holds (id : K → K)
      ((HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).encode y)) :
    Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit D) (Empty.elim : Empty → L) := by
  have decode : ∀ x : Fin n → L, Query.holds (id : K → K) valid x →
      ∃ a : hilbertChartPoints U p L, ∃ b,
        HilbertConeEncode.f (w.cones (H.classify _ (H.fibre (families a.1) a.2)))
          w.code (w.framed _) b = x := by
    intro x hx
    obtain ⟨⟨s,hs⟩,eq⟩ := codes x hx
    obtain ⟨y,b,hy⟩ := hs
    obtain ⟨a,ha⟩ := surj y
    subst y
    subst s
    exact ⟨a,b,eq⟩
  obtain ⟨graph,cover,target,unique,same,_,_⟩ :=
    w.matrixGraphFields473 matrix separate decode (fun a => legal (chartImage U p a))
  exact w.actualClassifies473 graph cover target unique same

#print axioms HilbertEmbeddedCones.reachedClassifies473
end Q473Plus.Effect.Payload
