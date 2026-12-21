import Q473HilbertPivotUnique
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem HilbertEmbeddedCones.candidatePivotCover473
    {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    {H : FineHilbertRepresentation q}
    {u : E ⟶ Y} {U : X.OpenCover.{0}} {p : X ⟶ Spec (.of K)}
    {families : ∀ i, H.Family (U.f i ≫ p)}
    {n r : ℕ} {valid : Query K (Fin n)}
    {orbit : Query K (Fin n ⊕ Fin n)}
    {D : PresentationCode K n}
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)
    : (⋃ j : Fin D.1, {x : Fin D.1 → L |
        D.2.2.1.holds (id : K → K) x ∧ x j ≠ 0}) =
        {x : Fin D.1 → L | D.2.2.1.holds (id : K → K) x} ∧
      ∀ x : Fin D.1 → L, D.2.2.1.holds (id : K → K) x →
        ∃! j : Fin D.1, x j = 1 ∧ (∀ i, i < j → x i = 0) ∧
          ∀ k : Fin D.1, x k ≠ 0 →
            Nonempty ↥(pullback (prod.lift p w.emb)
              (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K L)))
                (HilbertParameterCode.pivotPoint K k x ≫ w.chart k))) ∧
            HilbertParameterCode.pivotPoint K k
              (HilbertParameterCode.PivotCompat473.pivotTransition k
                (HilbertParameterCode.PivotCompat473.pivotTransition j x)) ≫ w.chart k =
              HilbertParameterCode.pivotPoint K k x ≫ w.chart k := by
  constructor
  · ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨_, hx, _⟩
      exact hx
    · intro hx
      obtain ⟨j, hj, _⟩ := w.unit x hx
      exact ⟨j, hx, by rw [hj]; exact one_ne_zero⟩
  intro x hx
  obtain ⟨j, hj, before⟩ := w.unit x hx
  have nz : x j ≠ 0 := by rw [hj]; exact one_ne_zero
  refine ⟨j, ⟨hj, before, ?_⟩, ?_⟩
  · intro k hk
    refine ⟨w.meet x hx k hk, ?_⟩
    rw [HilbertParameterCode.PivotCompat473.pivotTransition_eval (K := K) j k x nz hk]
  · rintro k ⟨hk, prior, _⟩
    rcases lt_trichotomy k j with h | h | h
    · exact False.elim (one_ne_zero (hk.symm.trans (before k h)))
    · exact h
    · exact False.elim (nz (prior j h))
#print axioms HilbertEmbeddedCones.candidatePivotCover473
end Q473Plus.Effect.Payload
