import Q473Plus.Effect.StdRawHilbert
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
variable {m : ℕ} (S : StandardChart m) (A : S.Raw)
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (c : ℕ → k)

structure SmoothProof where
  H : ℕ → ℕ
  G : ℕ → ℕ
  more : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank m)) Ω) →
    Ideal (MvPolynomial (Fin 1 × Fin (graphWidth m)) Ω) → Prop
  move : ∀ P Q, S.rawGood A (S.hilbertPair H G) more P Q →
    ∀ f : (Fin (embeddingRank m) → Ω) ≃ₗ[Ω] (Fin (embeddingRank m) → Ω),
    more (Ideal.map (framePull 1 f).toRingHom P)
      (Ideal.map (framePull 1 (segreChange S.matrix.idx f)).toRingHom Q)
  hilbert : ∀ x : Fin S.matrix.p → Ω,
    holds c (chartNormalQuery 0 S.matrix.ma S.matrix.left S.q) x →
    holds c (chartNormalQuery 0 S.matrix.mb S.matrix.right S.t) x →
    holds c (stdJacobian 0 S.matrix.data.eqX A.codimX) x →
    holds c (stdJacobian 0 S.matrix.data.graph A.codimG) x →
    ((∀ i, aeval x ((A.equations i).map fun t => C (t.1 : k) * ∏ j, X j ^ t.2 j).sum = 0) ↔
      Cut (coneIdeal c S.matrix.data.eqX x) S.d S.q ∧ Cut (coneIdeal c S.matrix.data.graph x) S.e S.t ∧
      S.hilbertPair H G (coneIdeal c S.matrix.data.eqX x) (coneIdeal c S.matrix.data.graph x))
  extra : ∀ x : Fin S.matrix.p → Ω,
    holds c (chartNormalQuery 0 S.matrix.ma S.matrix.left S.q) x →
    holds c (chartNormalQuery 0 S.matrix.mb S.matrix.right S.t) x →
    Cut (coneIdeal c S.matrix.data.eqX x) S.d S.q →
    Cut (coneIdeal c S.matrix.data.graph x) S.e S.t →
    (holds c S.test x ↔ more (coneIdeal c S.matrix.data.eqX x) (coneIdeal c S.matrix.data.graph x))

set_option maxHeartbeats 6000000 in
def smoothModel (hc : c 0 = 1) (B : S.SmoothProof (Ω := Ω) A c) :
    (S.rawChart A).Model (Ω := Ω) c where
  good := S.rawGood A (S.hilbertPair B.H B.G) B.more
  stable := S.hilbertStable A B.H B.G B.more B.move
  size := fun _ _ h => ⟨h.1.1,h.1.2.1⟩
  minors := fun _ _ h => h.2.1
  spec := by
    refine standardSaturate_spec (r := embeddingRank m) (n := graphWidth m)
      c 0 hc S.d S.e S.q S.t S.matrix.slots (S.rawQuery A)
      (S.rawGood A (S.hilbertPair B.H B.G) B.more) (fun _ _ h => ⟨h.1.1,h.1.2.1⟩) ?_
    intro x hx hy
    change holds c (chartNormalQuery 0 S.matrix.ma S.matrix.left S.q) x at hx
    change holds c (chartNormalQuery 0 S.matrix.mb S.matrix.right S.t) x at hy
    change holds c (S.rawQuery A) x ↔ S.rawGood A (S.hilbertPair B.H B.G) B.more
      (coneIdeal c S.matrix.data.eqX x) (coneIdeal c S.matrix.data.graph x)
    have sx := (stdNormalFacts (r := embeddingRank m) c 0 hc S.d S.q S.matrix.left x hx).2
    have sy := (stdNormalFacts (r := graphWidth m) c 0 hc S.e S.t S.matrix.right x hy).2
    have jx (hp : Cut (coneIdeal c S.matrix.data.eqX x) S.d S.q) :=
      stdJacobian_rank c 0 hc S.matrix.data.eqX A.codimX S.d x hp.2.2.1 hp.2.2.2.2 sx
    have jy (hq : Cut (coneIdeal c S.matrix.data.graph x) S.e S.t) :=
      stdJacobian_rank c 0 hc S.matrix.data.graph A.codimG S.e x hq.2.2.1 hq.2.2.2.2 sy
    have seg := segreTest_spec c 0 S.matrix.data.graph S.matrix.idx x
    have nd := nondegenerateChart_spec c 0 S.matrix.data.eqX x
    rw [rawQuery,holds,stdHilbertQuery_spec c 0 hc,rawGood]
    constructor
    · rintro ⟨he,h⟩
      simp only [holds] at h
      obtain ⟨hs,hn,ja,jb,ht⟩ := h
      have a := (B.hilbert x hx hy ja jb).mp he
      exact ⟨a,seg.mp hs,nd.mp hn,(jx a.1).mp ja,(jy a.2.1).mp jb,
        (B.extra x hx hy a.1 a.2.1).mp ht⟩
    · rintro ⟨a,hs,hn,ja,jb,ht⟩
      have u := (jx a.1).mpr ja
      have v := (jy a.2.1).mpr jb
      exact ⟨(B.hilbert x hx hy u v).mpr a,seg.mpr hs,nd.mpr hn,u,v,
        (B.extra x hx hy a.1 a.2.1).mpr ht⟩
end Q473Plus.Effect.RankTables.StandardChart

