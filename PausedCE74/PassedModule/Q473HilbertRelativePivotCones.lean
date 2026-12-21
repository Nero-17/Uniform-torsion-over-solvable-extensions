import Q473HilbertNormalizedCones
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open Q473Plus.HilbertConeGraph
noncomputable def hilbertRelativePivotCones473 {K L : Type} [Field K] [Field L] [Algebra K L]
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
    (nonzero : ∀ y x, coords y x ≠ 0)
    (Q : Scheme.{0}) (incl : E ⟶ Q) [Mono (prod.lift u incl)]
    (points : ∀ y, A y ↪ (Spec (.of L) ⟶ E))
    (overPoint : ∀ y x, points y x ≫ u = y.val)
    (affine : ∀ i : Fin r, Spec (.of (MvPolynomial {j : Fin r // j ≠ i} K)) ⟶ Q)
    (represents : ∀ y x i, coords y x i ≠ 0 →
      HilbertParameterCode.pivotPoint K i (coords y x) ≫ affine i = points y x ≫ incl)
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
    (legal : ∀ s, Query.holds (id : K → K) valid (code s)) :
    HilbertEmbeddedCones (L := L) H u U p families r valid orbit D := by
  classical
  have existsPivot : ∀ y x, ∃ k, coords y x k ≠ 0 := by
    intro y x
    by_contra h
    apply nonzero y x
    funext k
    exact Classical.byContradiction (fun hk => h ⟨k, hk⟩)
  choose pivot nzCoord using existsPivot
  have inject : ∀ y i, Set.InjOn (fun x j => coords y x j / coords y x i)
      {x | coords y x i ≠ 0} := by
    intro y i x hx z hz h
    have ratios : (fun k : {j : Fin r // j ≠ i} => coords y x k.val / coords y x i) =
        (fun k : {j : Fin r // j ≠ i} => coords y z k.val / coords y z i) :=
      funext fun k => congrFun h k.val
    have hp : HilbertParameterCode.pivotPoint K i (coords y x) =
        HilbertParameterCode.pivotPoint K i (coords y z) := by
      unfold HilbertParameterCode.pivotPoint
      rw [ratios]
    apply (points y).injective
    apply (cancel_mono (prod.lift u incl)).mp
    apply prod.hom_ext
    · simp only [Category.assoc, prod.lift_fst, overPoint]
    · simp only [Category.assoc, prod.lift_snd]
      rw [← represents y x i hx, ← represents y z i hz, hp]
  exact hilbertNormalizedCones473 H u U p families r valid orbit D P emb mono chart v nz geom
    support unit meet M A coords marks pivot nzCoord inject reflect admissible code framed graph test legal
end Q473Plus.Effect.Payload
