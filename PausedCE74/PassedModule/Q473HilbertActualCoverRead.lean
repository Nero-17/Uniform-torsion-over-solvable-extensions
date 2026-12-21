import Q473HilbertActualFrameRead
import HilbertSharedAtlas
import HilbertOverlap
import HilbertUniversalFrames
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000

attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL
theorem hilbertActualCoverRead473 {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Encodable K] [DecidableEq K] [Field L] [DecidableEq L] [IsAlgClosed L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n r : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    [Encodable (PresentationCode K n)] (fallback : PresentationCode K n)
    (W : Y.OpenCover.{0}) (F : HilbertReal24Frames u W L K n r orbit)
    (b : Spec (.of L) ⟶ Y) (lift : HilbertReal24Frames.LiftAt (U := W) b)
    (v : F.V (pullback u b)) (hv : v ≠ 0)
    (code : Fin r → PresentationCode K n)
    (passed : decide (∀ j ∈ F.frameCover473 b lift v,
      Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit (code j) = true) = true) :
    ∃ i, Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit
      (decodeAtlas1113 fallback i)) (Empty.elim : Empty → ℂ) ∧
      (∀ j ∈ F.frameCover473 b lift v, i ≤ Encodable.encode (code j) ∧
        scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit
          (decodeAtlas1113 fallback) (Encodable.encode (code j) + 1) = Option.some i) ∧
      ∀ (P : Scheme.{0}) (emb : X ⟶ P) (mono : Mono (prod.lift p emb))
        [IsPreimmersion (prod.lift p emb)]
        (chart : ∀ j : Fin (decodeAtlas1113 fallback i).1,
          Spec (.of (MvPolynomial {k : Fin (decodeAtlas1113 fallback i).1 // k ≠ j} K)) ⟶ P)
        [∀ j, Mono (chart j)]
        (coords : markedPoints p L → Fin (decodeAtlas1113 fallback i).1 → L)
        (nz : ∀ x, ∃ j, coords x j ≠ 0)
        (geom : ∀ x j, coords x j ≠ 0 →
          HilbertParameterCode.pivotPoint K j (coords x) ≫ chart j = x.val ≫ emb)
        (support : ∀ (x : markedPoints p L) j (z : Fin (decodeAtlas1113 fallback i).1 → L),
          HilbertParameterCode.pivotPoint K j z ≫ chart j = x.val ≫ emb → coords x j ≠ 0)
        (unit : ∀ x : Fin (decodeAtlas1113 fallback i).1 → L,
          (decodeAtlas1113 fallback i).2.2.1.holds (id : K → K) x → HilbertParameterCode.FirstUnit x)
        (meet : ∀ x : Fin (decodeAtlas1113 fallback i).1 → L,
          (decodeAtlas1113 fallback i).2.2.1.holds (id : K → K) x → ∀ j, x j ≠ 0 →
          Nonempty ↥(pullback (prod.lift p emb)
            (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K L)))
              (HilbertParameterCode.pivotPoint K j x ≫ chart j))))
        (compatible : ∀ x z : Fin n → L,
          Query.holds (id : K → K) orbit (Sum.elim x z) → Query.holds F.c orbit (Sum.elim x z))
        (graph : ∀ a : hilbertChartPoints U p L,
          let y := H.classify _ (H.fibre (families a.1) a.2)
          ∀ l : HilbertReal24Frames.LiftAt (U := W) y.val,
            Joint.relation (decodeAtlas1113 fallback i).2.2.2 (id : K → K)
              (F.read l.1 l.2.val)
              ((HilbertParameterCode.ofMovingPivot U emb mono chart coords nz geom).localCode a)),
    ∀ z : {x : Fin n → L // Query.holds (id : K → K) valid x},
      ∃ a : hilbertChartPoints U p L,
        let y := H.classify _ (H.fibre (families a.1) a.2)
        ∃ t, F.encode _ (pullback.fst u y.val) (pullback.snd u y.val) t = z.val := by
  obtain ⟨i, semantic, uniform, readback⟩ :=
    hilbertActualFrameRead473 H u U p families α field rep valid orbit fallback W F b lift v hv code passed
  refine ⟨i, semantic, uniform, ?_⟩
  intro P emb mono immersed chart chartsMono coords nz geom support unit meet compatible graph
  have image := HilbertParameterCode.immersedImage U emb mono chart coords nz geom support unit meet
  refine readback (HilbertParameterCode.ofMovingPivot U emb mono chart coords nz geom)
    image compatible ?_
  intro a
  let y := H.classify _ (H.fibre (families a.1) a.2)
  obtain ⟨j, x, hx⟩ := hilbert_lift_field_point W y.val
  let l : HilbertReal24Frames.LiftAt (U := W) y.val := ⟨j, x, hx⟩
  obtain ⟨t, ht⟩ := F.liftFrameExists y.val l
  refine ⟨t, ?_⟩
  change Joint.relation (decodeAtlas1113 fallback i).2.2.2 (id : K → K)
    (F.encode _ (pullback.fst u y.val) (pullback.snd u y.val) t)
    ((HilbertParameterCode.ofMovingPivot U emb mono chart coords nz geom).localCode a)
  rw [ht]
  exact graph a l
end Q473Plus.Effect.Payload
