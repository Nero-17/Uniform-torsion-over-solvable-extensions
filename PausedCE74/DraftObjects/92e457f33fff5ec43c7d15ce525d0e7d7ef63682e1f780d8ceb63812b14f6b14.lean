import Q473HilbertMatrixSample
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

theorem HilbertEmbeddedCones.actualClassifies473
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)
    (graph : ∀ (x : Fin n → L) (t : Fin D.1 → L),
      Joint.relation D.2.2.2 (id : K → K) x t ↔ w.actualGraph473 x t)
    (cover : ∀ x : Fin n → L, Query.holds (id : K → K) valid x → ∃ t, w.actualGraph473 x t)
    (target : ∀ x t, w.actualGraph473 x t → D.2.2.1.holds (id : K → K) t)
    (unique : ∀ x t s, w.actualGraph473 x t → w.actualGraph473 x s → t = s)
    (same : ∀ x z t, w.actualGraph473 x t → w.actualGraph473 z t →
      Query.holds (id : K → K) orbit (Sum.elim x z)) :
    Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit D) (Empty.elim : Empty → L) := by
  apply (Query.orbitSentence_spec (id : K → K) 1 valid orbit D (Empty.elim : Empty → L)).mpr
  refine {
    source := ?_
    target := ?_
    full := ?_
    single := ?_
    fiber := ?_
    transport := ?_ }
  · intro x t h
    obtain ⟨a,b,rfl,_⟩ := (graph x t).mp h
    exact w.legal ⟨_, w.framed (H.classify _ (H.fibre (families a.1) a.2)) b⟩
  · intro x t h
    exact target x t ((graph x t).mp h)
  · intro x h
    obtain ⟨t,ht⟩ := cover x h
    exact ⟨t,(graph x t).mpr ht⟩
  · intro x t s ht hs
    exact unique _ _ _ ((graph _ _).mp ht) ((graph _ _).mp hs)
  · intro x z t hx hz
    exact same _ _ _ ((graph _ _).mp hx) ((graph _ _).mp hz)
  · intro x z t hx ho
    exact (graph _ _).mpr (w.actualGraphStable473 _ _ _ ((graph _ _).mp hx) ho)

#print axioms HilbertEmbeddedCones.actualClassifies473
end Q473Plus.Effect.Payload
