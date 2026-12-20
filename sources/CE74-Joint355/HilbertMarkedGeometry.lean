import HilbertEmbeddedClassified
import HilbertConeReconstruct
import HilbertBoundedCode
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open Q473Plus.HilbertConeGraph
structure HilbertMarkedGeometry {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) where
  P : Scheme.{0}
  emb : X ⟶ P
  mono : Mono (prod.lift p emb)
  [immersed : IsPreimmersion (prod.lift p emb)]
  chart : ∀ j : Fin D.1, Spec (.of (MvPolynomial {i : Fin D.1 // i ≠ j} K)) ⟶ P
  [chartsMono : ∀ j, Mono (chart j)]
  v : markedPoints p L → Fin D.1 → L
  nz : ∀ x, ∃ i, v x i ≠ 0
  geom : ∀ x (j : Fin D.1), v x j ≠ 0 →
    HilbertParameterCode.pivotPoint K j (v x) ≫ chart j = x.val ≫ emb
  support : ∀ (x : markedPoints p L) j (z : Fin D.1 → L),
    HilbertParameterCode.pivotPoint K j z ≫ chart j = x.val ≫ emb → v x j ≠ 0
  unit : ∀ x : Fin D.1 → L, D.2.2.1.holds (id : K → K) x → HilbertParameterCode.FirstUnit x
  meet : ∀ x : Fin D.1 → L, D.2.2.1.holds (id : K → K) x → ∀ j, x j ≠ 0 →
    Nonempty ↥(pullback (prod.lift p emb)
      (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K L)))
        (HilbertParameterCode.pivotPoint K j x ≫ chart j)))
  M : Type
  A : markedPoints q L → Type
  [ag : ∀ y, AddCommGroup (A y)]
  coords : ∀ y, A y → Fin r → L
  mark : ∀ y, M → A y
  nonzero : ∀ y x, coords y x ≠ 0
  separates : ∀ y x z, ∀ a b : L, a ≠ 0 → a • coords y x = b • coords y z → x = z
  fine : ∀ y z (e : (Fin r → L) ≃ₗ[L] (Fin r → L)) (f : A y ≃+ A z),
    (∀ x, ∃ a : L, a ≠ 0 ∧ e (coords y x) = a • coords z (f x)) →
    (∀ i, f (mark y i) = mark z i) → y = z
  read : (Fin n → L) → ∀ i : Label M, Set (slots i → Fin r → L)
  unique : Set.InjOn read {x | Query.holds (id : K → K) valid x}
  written : ∀ y (a : (Fin r → L) ≃ₗ[L] (Fin r → L)),
    ∃ x, Query.holds (id : K → K) valid x ∧
      read x = hilbertPush (fun v => a v) (family L (coords y) (mark y))
  graph : ∀ t : hilbertChartPoints U p L, ∃ (x : Fin n → L)
      (a : (Fin r → L) ≃ₗ[L] (Fin r → L)),
      let y := H.classify _ (H.fibre (families t.1) t.2)
      Query.holds (id : K → K) valid x ∧
      read x = hilbertPush (fun v => a v) (family L (coords y) (mark y)) ∧
      Joint.relation D.2.2.2 (id : K → K) x
        ((HilbertParameterCode.ofMovingPivot U emb mono chart v nz geom).localCode t)
  orbitTest : ∀ x z : Fin n → L, Query.holds (id : K → K) orbit (Sum.elim x z) ↔
    ∃ B C : Matrix (Fin r) (Fin r) L, B * C = 1 ∧ C * B = 1 ∧
      Query.holds (id : K → K) valid x ∧ Query.holds (id : K → K) valid z ∧
      hilbertPush (fun v => B.mulVec v) (read x) = read z

theorem HilbertMarkedGeometry.separation {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertMarkedGeometry (L := L) H u U p families r valid orbit D)
    (y z : markedPoints q L) (e : (Fin r → L) ≃ₗ[L] (Fin r → L)) :
    letI := w.ag
    hilbertPush (fun v => e v) (family L (w.coords y) (w.mark y)) =
      family L (w.coords z) (w.mark z) → y = z := by
  letI := w.ag
  intro h
  obtain ⟨f,hf,hm⟩ := reconstruct (w.coords y) (w.coords z) e (w.mark y) (w.mark z)
    (w.nonzero y) (w.separates y) (w.separates z) h
  exact w.fine y z e f hf hm

#print axioms HilbertMarkedGeometry.separation
end Q473Plus.Effect.Payload
