import HilbertGeometryCount
import HilbertNormalTable
import HilbertPolarTransfer
import HilbertConeReframe
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open Q473Plus.HilbertConeGraph
structure HilbertPolarGeometry {K L : Type} [Field K] [Field L] [Algebra K L]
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
  Dual : markedPoints q L → Type
  [dualGroup : ∀ y, AddCommGroup (Dual y)]
  pol : ∀ y, A y →+ Dual y
  dual : ∀ y z, (A y ≃+ A z) → (Dual z →+ Dual y)
  N : ℕ
  surj : ∀ y, Function.Surjective (fun x : A y => (2*N) • x)
  hyper : ∀ y z (e : (Fin r → L) ≃ₗ[L] (Fin r → L)) (f : A y ≃+ A z),
    (∀ x, ∃ a : L, a ≠ 0 ∧ e (coords y x) = a • coords z (f x)) →
    ∀ x, dual y z f ((2*N) • pol z (f x)) = (2*N) • pol y x
  fine : ∀ y z (e : (Fin r → L) ≃ₗ[L] (Fin r → L)) (f : A y ≃+ A z),
    (∀ x, ∃ a : L, a ≠ 0 ∧ e (coords y x) = a • coords z (f x)) →
    (∀ x, dual y z f (pol z (f x)) = pol y x) →
    (∀ i, f (mark y i) = mark z i) → y = z
  read : (Fin n → L) → ∀ i : Label M, Set (slots i → Fin r → L)
  table : HilbertBoundedCode.Table L (Label M) slots n r
  normal : ∀ x, Query.holds (id : K → K) valid x → table.reads (read x) x
  written : ∀ y (a : (Fin r → L) ≃ₗ[L] (Fin r → L)),
    ∃ x, Query.holds (id : K → K) valid x ∧
      read x = family L (fun t => a (coords y t)) (mark y)
  graph : ∀ t : hilbertChartPoints U p L, ∃ (x : Fin n → L)
      (a : (Fin r → L) ≃ₗ[L] (Fin r → L)),
      let y := H.classify _ (H.fibre (families t.1) t.2)
      Query.holds (id : K → K) valid x ∧
      read x = family L (fun t => a (coords y t)) (mark y) ∧
      Joint.relation D.2.2.2 (id : K → K) x
        ((HilbertParameterCode.ofMovingPivot U emb mono chart v nz geom).localCode t)
  orbitTest : ∀ x z : Fin n → L, Query.holds (id : K → K) orbit (Sum.elim x z) ↔
    ∃ B C : Matrix (Fin r) (Fin r) L, B * C = 1 ∧ C * B = 1 ∧
      Query.holds (id : K → K) valid x ∧ Query.holds (id : K → K) valid z ∧
      hilbertPush (fun v => B.mulVec v) (read x) = read z

theorem HilbertPolarGeometry.marked {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertPolarGeometry (L := L) H u U p families r valid orbit D)
    : Nonempty (HilbertMarkedGeometry (L := L) H u U p families r valid orbit D) := by
  letI := w.ag
  letI := w.dualGroup
  letI := w.immersed
  letI := w.chartsMono
  refine ⟨{
    P := w.P
    emb := w.emb
    mono := w.mono
    immersed := w.immersed
    chart := w.chart
    chartsMono := w.chartsMono
    v := w.v
    nz := w.nz
    geom := w.geom
    support := w.support
    unit := w.unit
    meet := w.meet
    M := w.M
    A := w.A
    ag := w.ag
    coords := w.coords
    mark := w.mark
    nonzero := w.nonzero
    separates := w.separates
    fine := fun y z e f he hm => w.fine y z e f he
      (polar_transfer w.N f (w.dual y z f) (w.pol y) (w.pol z) (w.surj y) (w.hyper y z e f he)) hm
    read := w.read
    unique := w.table.injective w.read _ w.normal
    written := ?_
    graph := ?_
    orbitTest := w.orbitTest }⟩
  · intro y a
    obtain ⟨x,hx,hr⟩ := w.written y a
    exact ⟨x,hx,hr.trans (family_push L (w.coords y) (w.mark y) a.toLinearMap).symm⟩
  · intro t
    obtain ⟨x,a,hx,hr,hg⟩ := w.graph t
    let y := H.classify _ (H.fibre (families t.1) t.2)
    exact ⟨x,a,hx,hr.trans (family_push L (w.coords y) (w.mark y) a.toLinearMap).symm,hg⟩

#print axioms HilbertPolarGeometry.marked
end Q473Plus.Effect.Payload
