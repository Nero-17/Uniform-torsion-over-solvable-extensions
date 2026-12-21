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

theorem HilbertEmbeddedCones.matrixGraphFields473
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
    (decode : ∀ x : Fin n → L, Query.holds (id : K → K) valid x →
      ∃ a : hilbertChartPoints U p L, ∃ b,
        HilbertConeEncode.f (w.cones (H.classify _ (H.fibre (families a.1) a.2)))
          w.code (w.framed _) b = x)
    (chart : ∀ a : hilbertChartPoints U p L, D.2.2.1.holds (id : K → K)
      ((HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode a)) :
    (∀ (x : Fin n → L) (t : Fin D.1 → L), Joint.relation D.2.2.2 (id : K → K) x t ↔ w.actualGraph473 x t) ∧
    (∀ x : Fin n → L, Query.holds (id : K → K) valid x → ∃ t, w.actualGraph473 x t) ∧
    (∀ x t, w.actualGraph473 x t → D.2.2.1.holds (id : K → K) t) ∧
    (∀ x t s, w.actualGraph473 x t → w.actualGraph473 x s → t = s) ∧
    (∀ x z t, w.actualGraph473 x t → w.actualGraph473 z t →
      Query.holds (id : K → K) orbit (Sum.elim x z)) ∧
    (∀ (x : Fin n → L) (t : Fin D.1 → L), Joint.relation D.2.2.2 (id : K → K) x t → Query.holds (id : K → K) valid x) ∧
    (∀ (x z : Fin n → L) (t : Fin D.1 → L), Joint.relation D.2.2.2 (id : K → K) x t →
      Query.holds (id : K → K) orbit (Sum.elim x z) →
      Joint.relation D.2.2.2 (id : K → K) z t) := by
  have graph := fun x t => (matrix x t).trans (w.matrixOrbitGraph473 x t).symm
  refine ⟨graph, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x h
    obtain ⟨a,b,hb⟩ := decode x h
    exact ⟨_,a,b,hb,rfl⟩
  · rintro x t ⟨a,b,hb,rfl⟩
    exact chart a
  · intro x t s ht hs
    exact (w.actualGraphComparison473 separate x x t s ht hs).mp
      (w.actualGraphSource473 x t ht).2
  · intro x z t hx hz
    exact (w.actualGraphComparison473 separate x z t t hx hz).mpr rfl
  · intro x t h
    exact (w.actualGraphSource473 x t ((graph x t).mp h)).1
  · intro x z t h ho
    exact (graph z t).mpr (w.actualGraphStable473 x z t ((graph x t).mp h) ho)

#print axioms HilbertEmbeddedCones.matrixGraphFields473
end Q473Plus.Effect.Payload

