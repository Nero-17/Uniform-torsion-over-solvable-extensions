import Q473HilbertMarkedGraphInterpret
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open Q473Plus.HilbertConeGraph
theorem hilbertMinorGraphInterpret473 {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K] [Field L] [IsAlgClosed L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (P : Scheme.{0})
    (emb : X ⟶ P)
    (mono : Mono (prod.lift p emb))
    [immersed : IsPreimmersion (prod.lift p emb)]
    (chart : ∀ j : Fin D.1, Spec (.of (MvPolynomial {i : Fin D.1 // i ≠ j} K)) ⟶ P)
    [chartsMono : ∀ j, Mono (chart j)]
    (v : markedPoints p L → Fin D.1 → L)
    (nz : ∀ x, ∃ i, v x i ≠ 0)
    (geom : ∀ x (j : Fin D.1), v x j ≠ 0 →
    HilbertParameterCode.pivotPoint K j (v x) ≫ chart j = x.val ≫ emb)
    (support : ∀ (x : markedPoints p L) j (z : Fin D.1 → L),
    HilbertParameterCode.pivotPoint K j z ≫ chart j = x.val ≫ emb → v x j ≠ 0)
    (unit : ∀ x : Fin D.1 → L, D.2.2.1.holds (id : K → K) x → HilbertParameterCode.FirstUnit x)
    (meet : ∀ x : Fin D.1 → L, D.2.2.1.holds (id : K → K) x → ∀ j, x j ≠ 0 →
    Nonempty ↥(pullback (prod.lift p emb)
      (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K L)))
        (HilbertParameterCode.pivotPoint K j x ≫ chart j))))
    (M : Type)
    (A : markedPoints q L → Type)
    [groups : ∀ y, AddCommGroup (A y)]
    (coords : ∀ y, A y → Fin r → L)
    (marks : ∀ y, M → A y)
    (pivot : ∀ y, A y → Fin r)
    (hpivot : ∀ y x, coords y x (pivot y x) ≠ 0)
    (minor : ∀ y (x z : A y), (∀ i j, coords y x i * coords y z j =
      coords y z i * coords y x j) → x = z)
    (reflect : ∀ y z (e : (Fin r → L) ≃ₗ[L] (Fin r → L)) (f : A y ≃+ A z),
    (∀ x, ∃ a : L, a ≠ 0 ∧ e (coords y x) = a • coords z (f x)) →
    (∀ j, f (marks y j) = marks z j) → y = z)
    (admissible : (∀ i : Label M, Set (slots i → Fin r → L)) → Prop)
    (code : {s // admissible s} ↪ (Fin n → L))
    (framed : ∀ (y : markedPoints q L) (a : (Fin r → L) ≃ₗ[L] (Fin r → L)),
    admissible (hilbertPush (fun v => a v) (family L (coords y) (marks y))))
    (graph : ∀ a : hilbertChartPoints U p L, ∃ b,
      Joint.relation D.2.2.2 (id : K → K)
        (HilbertConeEncode.f (family L (coords (H.classify _ (H.fibre (families a.1) a.2))) (marks (H.classify _ (H.fibre (families a.1) a.2))))
          code (framed _) b)
        ((HilbertParameterCode.ofMovingPivot U emb mono chart v nz geom).localCode a))
    (test : ∀ x z : Fin n → L, Query.holds (id : K → K) orbit (Sum.elim x z) ↔
    ∃ A B : Matrix (Fin r) (Fin r) L, A * B = 1 ∧ B * A = 1 ∧
      hilbertConeTransport (hilbertFrameCode code) A x z)
    (legal : ∀ s, Query.holds (id : K → K) valid (code s))  
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true) :
    Nonempty (HilbertChartInterpretation U p q (H.maps U p families) id valid orbit D L) := by
  have nonzero : ∀ y x, coords y x ≠ 0 := fun y x h => hpivot y x (congrFun h (pivot y x))
  have separate : ∀ y (x z : A y) (a b : L), a ≠ 0 → a • coords y x = b • coords y z → x = z := by
    intro y x z a b ha h
    apply minor y x z
    intro i j
    have hi : a * coords y x i = b * coords y z i := congrFun h i
    have hj : a * coords y x j = b * coords y z j := congrFun h j
    apply mul_left_cancel₀ ha
    calc
      _ = (a * coords y x i) * coords y z j := (mul_assoc _ _ _).symm
      _ = (b * coords y z i) * coords y z j := by rw [hi]
      _ = coords y z i * (b * coords y z j) := by ac_rfl
      _ = coords y z i * (a * coords y x j) := by rw [hj]
      _ = a * (coords y z i * coords y x j) := by ac_rfl
  exact hilbertMarkedGraphInterpret473 H u U p families r valid orbit D P emb mono chart v nz geom
    support unit meet M A coords marks nonzero separate reflect admissible code framed graph test legal
    α field rep ok
end Q473Plus.Effect.Payload
