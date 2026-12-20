import Q473Plus.Effect.StdRaw
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
variable {m : ℕ} (S : StandardChart m) (A : S.Raw)
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (c : ℕ → k)

set_option maxHeartbeats 6000000 in
def rawModel (hc : c 0 = 1) (B : S.RawProof (Ω := Ω) A c) :
    (S.rawChart A).Model (Ω := Ω) c where
  good := S.rawGood A B.hilb B.more
  stable := B.stable
  size := fun _ _ h => ⟨h.1.1,h.1.2.1⟩
  minors := fun _ _ h => h.2.1
  spec := by
    refine standardSaturate_spec (r := embeddingRank m) (n := graphWidth m)
      c 0 hc S.d S.e S.q S.t S.matrix.slots (S.rawQuery A)
      (S.rawGood A B.hilb B.more) (fun _ _ h => ⟨h.1.1,h.1.2.1⟩) ?_
    intro x hx hy
    change holds c (chartNormalQuery 0 S.matrix.ma S.matrix.left S.q) x at hx
    change holds c (chartNormalQuery 0 S.matrix.mb S.matrix.right S.t) x at hy
    change holds c (S.rawQuery A) x ↔ S.rawGood A B.hilb B.more
      (coneIdeal c S.matrix.data.eqX x) (coneIdeal c S.matrix.data.graph x)
    rw [rawQuery,holds,stdHilbertQuery_spec c 0 hc,B.hilbert x hx hy,rawGood]
    refine and_congr_right fun h => ?_
    obtain ⟨hp,hq,_⟩ := h
    have sx := (stdNormalFacts (r := embeddingRank m) c 0 hc S.d S.q S.matrix.left x hx).2
    have sy := (stdNormalFacts (r := graphWidth m) c 0 hc S.e S.t S.matrix.right x hy).2
    exact and_congr (segreTest_spec c 0 S.matrix.data.graph S.matrix.idx x)
      (and_congr (nondegenerateChart_spec c 0 S.matrix.data.eqX x)
       (and_congr (stdJacobian_rank c 0 hc S.matrix.data.eqX A.codimX S.d x hp.2.2.1 hp.2.2.2.2 sx)
        (and_congr (stdJacobian_rank c 0 hc S.matrix.data.graph A.codimG S.e x hq.2.2.1 hq.2.2.2.2 sy)
          (B.extra x hx hy hp hq))))
end Q473Plus.Effect.RankTables.StandardChart

