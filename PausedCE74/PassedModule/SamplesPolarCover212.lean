import HilbertPolarGeometry

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open Q473Plus.HilbertConeGraph
theorem HilbertPolarGeometry.covered212 {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertPolarGeometry (L := L) H u U p families r valid orbit D)
    : ∀ x : Fin D.1 → L, D.2.2.1.holds (id : K → K) x →
      ∃ z : Fin n → L, Query.holds (id : K → K) valid z ∧
        Joint.relation D.2.2.2 (id : K → K) z x := by
  letI := w.immersed
  letI := w.chartsMono
  let param := HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom
  have image := HilbertParameterCode.immersedImage U w.emb w.mono w.chart w.v w.nz
    w.geom w.support w.unit w.meet
  intro x hx
  obtain ⟨a,ha⟩ := param.cover image x hx
  obtain ⟨z,b,hz,_,hgraph⟩ := w.graph a
  rw [← ha]
  exact ⟨z,hz,hgraph⟩

#print axioms HilbertPolarGeometry.covered212
end Q473Plus.Effect.Payload
