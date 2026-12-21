import HilbertEmbeddedCones
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
noncomputable def embeddedToChart473 {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)
    (g : X ⟶ Y) (restrict : ∀ j, U.f j ≫ g = H.maps U p families j)
    (base : g ≫ q = p) (zero : Y ⟶ E) (hz : zero ≫ u = 𝟙 Y) :
    HilbertChartCones (L := L) H u U p families r valid orbit D where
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
  g := g
  restrict := restrict
  base := base
  zero := zero
  hz := hz
  f := fun y => HilbertConeEncode.f (w.cones y) w.code (w.framed y)
  graph := w.graph
  I := w.I
  arity := w.arity
  cones := w.cones
  admissible := w.admissible
  code := w.code
  rep := fun y => HilbertConeEncode.rep (w.cones y) w.code (w.framed y)
  test := w.test
  legal := w.legal
  separate := hilbertSeparateCones (V := fun _ : markedPoints q L => Fin r → L)
    w.cones w.classify

#print axioms embeddedToChart473
end Q473Plus.Effect.Payload
