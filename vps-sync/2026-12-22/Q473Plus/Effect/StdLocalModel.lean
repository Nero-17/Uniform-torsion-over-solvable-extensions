import Q473Plus.Effect.StdLocalChart
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
variable {m : ℕ} (S : StandardChart m) (A : S.Raw)
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (c : ℕ → k)
set_option maxHeartbeats 6000000 in
def localModel (hc : c 0 = 1) (ref : HermannBound Ω) (B : S.LocalProof (Ω := Ω) A c) :
    (S.localChart A).Model (Ω := Ω) c where
  good := S.localGood A B.H B.G
  stable := by
    apply S.hilbertStable A
    intro P Q h f
    exact ⟨pureCone_move P f h.2.2.2.2.2.1,pureCone_move Q _ h.2.2.2.2.2.2⟩
  size := fun _ _ h => ⟨h.1.1,h.1.2.1⟩
  minors := fun _ _ h => h.2.1
  spec := by
    refine standardSaturate_spec (r := embeddingRank m) (n := graphWidth m)
      c 0 hc S.d S.e S.q S.t S.matrix.slots (S.localQuery A)
      (S.localGood A B.H B.G) (fun _ _ h => ⟨h.1.1,h.1.2.1⟩) ?_
    intro x hx hy
    change holds c (chartNormalQuery 0 S.matrix.ma S.matrix.left S.q) x at hx
    change holds c (chartNormalQuery 0 S.matrix.mb S.matrix.right S.t) x at hy
    change holds c (S.localQuery A) x ↔ S.localGood A B.H B.G
      (coneIdeal c S.matrix.data.eqX x) (coneIdeal c S.matrix.data.graph x)
    have sx := (stdNormalFacts (r := embeddingRank m) c 0 hc S.d S.q S.matrix.left x hx).2
    have sy := (stdNormalFacts (r := graphWidth m) c 0 hc S.e S.t S.matrix.right x hy).2
    have seg := segreTest_spec c 0 S.matrix.data.graph S.matrix.idx x
    have nd := nondegenerateChart_spec c 0 S.matrix.data.eqX x
    rw [localQuery,holds,stdHilbertQuery_spec c 0 hc]
    constructor
    · rintro ⟨he,h⟩
      simp only [holds] at h
      obtain ⟨hs,hn,ja,jb⟩ := h
      obtain ⟨a,b⟩ := B.sound x hx hy he ja jb
      have hx' := localSmooth_jacobian c ref hc S.matrix.data.eqX A.codimX x ja
      have hy' := localSmooth_jacobian c ref hc S.matrix.data.graph A.codimG x jb
      exact ⟨a,seg.mp hs,nd.mp hn,
        (stdJacobian_rank c 0 hc S.matrix.data.eqX A.codimX S.d x a.1.2.2.1 a.1.2.2.2.2 sx).mp hx',
        (stdJacobian_rank c 0 hc S.matrix.data.graph A.codimG S.e x a.2.1.2.2.1 a.2.1.2.2.2.2 sy).mp hy',b⟩
    · intro h
      obtain ⟨a,b,d⟩ := B.complete x hx hy h
      exact ⟨a,seg.mpr h.2.1,nd.mpr h.2.2.1,b,d⟩
end Q473Plus.Effect.RankTables.StandardChart

