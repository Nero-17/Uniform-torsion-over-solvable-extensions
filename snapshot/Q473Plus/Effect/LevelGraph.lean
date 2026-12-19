import Q473Plus.Effect.ReductionGraph
import Q473Plus.Effect.SkewPair
namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.Main Q473.ModelBridge Q473.DepthBridge
theorem level_graph_action {K R V : Type} [Field K] [Ring R] [AddCommGroup V] [Module R V]
    {A : AbelianVariety K} {N : ℕ} {L : Subring R}
    (e : ↥(groundOrder A) ≃+* ↥L) (Λ : AddSubgroup V)
    (t : ↥(division (V ⧸ Λ) N) ≃+ ↥(division A.Points N))
    (pres : ∀ z : L, ∀ x ∈ Λ, z.val • x ∈ Λ)
    (nat : ∀ (z : L) x, (t.symm (groundLevel N e z x)).val =
      QuotientAddGroup.map Λ Λ (DistribSMul.toAddMonoidHom V z.val) (pres z) (t.symm x).val)
    (z : L) (v : V) (x : ↥(division A.Points N)) (h : (v,x) ∈ reductionGraph Λ t) :
    (z.val • v,groundLevel N e z x) ∈ reductionGraph Λ t := by
  exact reductionGraph_action Λ t (DistribSMul.toAddMonoidHom V z.val) (pres z)
    (groundLevel N e z) (nat z) v x h

theorem skew_graph_action {K R V : Type} [Field K] [Ring R] [StarRing R] [AddCommGroup V] [Module R V]
    {A : AbelianVariety K} {N : ℕ} {L : Subring R}
    (B : BinaryProduct A A) (e : ↥(groundOrder A) ≃+* ↥L)
    (hs : ∀ z ∈ L, star z ∈ L) (Λ : AddSubgroup V)
    (t : ↥(division (V ⧸ Λ) N) ≃+ ↥(division A.Points N))
    (pres : ∀ z : L, ∀ x ∈ Λ, z.val • x ∈ Λ)
    (nat : ∀ (z : L) x, (t.symm (groundLevel N e z x)).val =
      QuotientAddGroup.map Λ Λ (DistribSMul.toAddMonoidHom V z.val) (pres z) (t.symm x).val)
    (z : L) (v : V × V) (x : ↥(division B.variety.Points N))
    (h : (v,x) ∈ pairReduction (reductionGraph Λ t) (divisionPair B.points N)) :
    ((z.val • v.2,-(star z.val • v.1)),skewLevel B N e hs z x) ∈
      pairReduction (reductionGraph Λ t) (divisionPair B.points N) := by
  exact pairReduction_skew (reductionGraph Λ t) (divisionPair B.points N) L hs
    (groundLevel N e) (skewLevel B N e hs) (level_graph_action e Λ t pres nat)
    (skewLevel_apply B N e hs) z v x h

end Q473Plus.Effect.RankTables
