import HilbertEmbeddedCones
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem HilbertEmbeddedCones.uniquePivotMeet473
    {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    {H : FineHilbertRepresentation q}
    {u : E ⟶ Y} {U : X.OpenCover.{0}} {p : X ⟶ Spec (.of K)}
    {families : ∀ i, H.Family (U.f i ≫ p)}
    {n r : ℕ} {valid : Query K (Fin n)}
    {orbit : Query K (Fin n ⊕ Fin n)}
    {D : PresentationCode K n}
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)
    (x : Fin D.1 → L) (hx : D.2.2.1.holds (id : K → K) x) :
    ∃! j : Fin D.1, x j = 1 ∧ (∀ i, i < j → x i = 0) ∧
      Nonempty ↥(pullback (prod.lift p w.emb)
        (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K L)))
          (HilbertParameterCode.pivotPoint K j x ≫ w.chart j))) := by
  obtain ⟨j, hj, before⟩ := w.unit x hx
  have nz : x j ≠ 0 := by rw [hj]; exact one_ne_zero
  refine ⟨j, ⟨hj, before, w.meet x hx j nz⟩, ?_⟩
  rintro k ⟨hk, prior, _⟩
  rcases lt_trichotomy k j with h | h | h
  · exact False.elim (one_ne_zero (hk.symm.trans (before k h)))
  · exact h
  · exact False.elim (nz (prior j h))

end Q473Plus.Effect.Payload
