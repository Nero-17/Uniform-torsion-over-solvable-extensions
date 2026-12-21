import HilbertGlobalData

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags

set_option maxHeartbeats 5500000

theorem HilbertGlobalData.orderedClassifier185 {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertGlobalData (L := L) H u U p families r valid orbit D) :
    letI := w.ag
    letI := w.mod
    ∃ code : hilbertChartPoints U p L → {z : Fin n → L // Query.holds (id : K → K) valid z},
      (∀ a, (code a).val =
        w.encode _ (pullback.fst (pullback.snd u (H.maps U p families a.1)) a.2.val ≫
          pullback.fst u (H.maps U p families a.1))
          (pullback.snd (pullback.snd u (H.maps U p families a.1)) a.2.val) (w.frame a)) ∧
      (∀ a, Joint.relation D.2.2.2 (id : K → K) (code a).val (w.param.localCode a)) ∧
      (∀ a, (H.classify _ (w.decode (code a))).val = a.2.val ≫ H.maps U p families a.1) ∧
      ∀ j : ℕ, ∀ xs : Fin j → hilbertChartPoints U p L, ∀ i k,
        H.classify _ (w.decode (code (xs i))) = H.classify _ (w.decode (code (xs k))) ↔
          (xs i).2.val ≫ H.maps U p families (xs i).1 =
            (xs k).2.val ≫ H.maps U p families (xs k).1 := by
  letI := w.ag
  letI := w.mod
  have point (a : hilbertChartPoints U p L) :
      ∃ z : {z : Fin n → L // Query.holds (id : K → K) valid z},
        z.val = w.encode _ (pullback.fst (pullback.snd u (H.maps U p families a.1)) a.2.val ≫
          pullback.fst u (H.maps U p families a.1))
          (pullback.snd (pullback.snd u (H.maps U p families a.1)) a.2.val) (w.frame a) ∧
        Joint.relation D.2.2.2 (id : K → K) z.val (w.param.localCode a) ∧
        (H.classify _ (w.decode z)).val = a.2.val ≫ H.maps U p families a.1 := by
    obtain ⟨y,b,eq,hy⟩ := H.universalEvaluation u U p families w.V w.sections w.encode
      w.invariant w.frame a
    obtain ⟨hv,hs⟩ := w.sound y b
    exact ⟨⟨_,hv⟩,eq,w.relation a y hy b,(congrArg Subtype.val hs).trans hy.symm⟩
  choose code spec using point
  refine ⟨code,fun a => (spec a).1,fun a => (spec a).2.1,fun a => (spec a).2.2,?_⟩
  intro j xs i k
  rw [← (spec (xs i)).2.2,← (spec (xs k)).2.2]
  exact ⟨congrArg Subtype.val,Subtype.ext⟩

#print axioms HilbertGlobalData.orderedClassifier185
end Q473Plus.Effect.Payload
