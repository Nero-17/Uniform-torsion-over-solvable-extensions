import Q473Plus.Effect.StdLocalBridge
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
variable {m : ℕ} (S : StandardChart m) (A : S.Raw)
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (c : ℕ → k)

structure HilbertEquations where
  H : ℕ → ℕ
  G : ℕ → ℕ
  q : H S.d = S.q
  t : G S.e = S.t
  codimX : A.codimX < embeddingRank m
  codimG : A.codimG < graphWidth m
  equations : ∀ x : Fin S.matrix.p → Ω,
    holds c (chartNormalQuery 0 S.matrix.ma S.matrix.left S.q) x →
    holds c (chartNormalQuery 0 S.matrix.mb S.matrix.right S.t) x →
    ((∀ i, aeval x ((A.equations i).map fun t => C (t.1 : k) * ∏ j, X j ^ t.2 j).sum = 0) ↔
      (∃ U, HilbertLift (Ideal.span (Set.range fun i => (S.matrix.data.eqX i).poly
        (familyCoeff c x))) U S.d H) ∧
      (∃ V, HilbertLift (Ideal.span (Set.range fun i => (S.matrix.data.graph i).poly
        (familyCoeff c x))) V S.e G))

set_option maxHeartbeats 6000000 in
def localProofOfEquations (hc : c 0 = 1) (ref : HermannBound Ω) (jac : SmoothCriterion Ω)
    (B : S.HilbertEquations (Ω := Ω) A c) : S.LocalProof (Ω := Ω) A c where
  H := B.H
  G := B.G
  sound := by
    intro x hx hy he ja jb
    obtain ⟨a,b⟩ := (B.equations x hx hy).mp he
    obtain ⟨px,tx,ux⟩ := lift_to_cut jac _ B.codimX B.H B.q a
      ((stdLocalSmooth_criterion ref c 0 hc S.matrix.data.eqX A.codimX x).mp ja)
    obtain ⟨py,ty,uy⟩ := lift_to_cut jac _ B.codimG B.G B.t b
      ((stdLocalSmooth_criterion ref c 0 hc S.matrix.data.graph A.codimG x).mp jb)
    exact ⟨⟨px,py,tx,ty⟩,ux,uy⟩
  complete := by
    intro x hx hy h
    have sx := (stdNormalFacts (r := embeddingRank m) c 0 hc S.d S.q S.matrix.left x hx).2
    have sy := (stdNormalFacts (r := graphWidth m) c 0 hc S.e S.t S.matrix.right x hy).2
    obtain ⟨a,ja⟩ := cut_to_lift jac (fun i => (S.matrix.data.eqX i).poly (familyCoeff c x))
      B.codimX B.H sx h.1.1 h.1.2.2.1 h.2.2.2.2.2.1 h.2.2.2.1
    obtain ⟨b,jb⟩ := cut_to_lift jac (fun i => (S.matrix.data.graph i).poly (familyCoeff c x))
      B.codimG B.G sy h.1.2.1 h.1.2.2.2 h.2.2.2.2.2.2 h.2.2.2.2.1
    exact ⟨(B.equations x hx hy).mpr ⟨a,b⟩,
      (stdLocalSmooth_criterion ref c 0 hc S.matrix.data.eqX A.codimX x).mpr ja,
      (stdLocalSmooth_criterion ref c 0 hc S.matrix.data.graph A.codimG x).mpr jb⟩
end Q473Plus.Effect.RankTables.StandardChart

