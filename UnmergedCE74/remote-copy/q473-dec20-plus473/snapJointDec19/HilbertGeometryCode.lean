import HilbertMarkedGeometry
import HilbertBoundedTransport
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open Q473Plus.HilbertConeGraph
theorem HilbertMarkedGeometry.embedded {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertMarkedGeometry (L := L) H u U p families r valid orbit D)
    : Nonempty (HilbertEmbeddedCones (L := L) H u U p families r valid orbit D) := by
  letI := w.ag
  letI := w.immersed
  letI := w.chartsMono
  let legal := fun x : Fin n → L => Query.holds (id : K → K) valid x
  let code := HilbertBoundedCode.code w.read legal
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
    I := Label w.M
    arity := slots
    cones := fun y => family L (w.coords y) (w.mark y)
    admissible := HilbertBoundedCode.admissible w.read legal
    code := code
    framed := w.written
    graph := ?_
    test := ?_
    legal := HilbertBoundedCode.legal w.read legal
    classify := HilbertMarkedGeometry.separation H u U p families r valid orbit D w }⟩
  · intro t
    obtain ⟨x,a,hx,hread,hgraph⟩ := w.graph t
    let y := H.classify _ (H.fibre (families t.1) t.2)
    have eq : code ⟨_, w.written y a⟩ = x := by
      apply w.unique (HilbertBoundedCode.legal w.read legal _) hx
      exact (HilbertBoundedCode.readback w.read legal ⟨_,w.written y a⟩).trans hread.symm
    refine ⟨a, ?_⟩
    unfold HilbertConeEncode.f
    rw [eq]
    exact hgraph
  · intro x z
    rw [w.orbitTest]
    simp only [code, HilbertBoundedCode.transport w.read legal w.unique]
    rfl

#print axioms HilbertMarkedGeometry.embedded
end Q473Plus.Effect.Payload
