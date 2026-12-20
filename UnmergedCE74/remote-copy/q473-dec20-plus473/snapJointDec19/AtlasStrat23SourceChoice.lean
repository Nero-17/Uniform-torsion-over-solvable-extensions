import AtlasStrat23SourceRank

namespace Q473Plus.Effect.FiniteProof
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked Strat22
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]

theorem SourceCut.choose_minimal {G : GeometricFamily K} (good : Good G)
    (target : ℕ × ℕ) (bound : Strat22.size G ≤ target)
    (dominates : Ranked K → ℕ → Prop)
    (build : ∀ a : Ranked K, a.family = G → AtlasLocal a →
      a.rank = Strat22.size G → ∃ s : SourceCut K, s.a = a ∧ dominates a s.n) :
    ∃ s : SourceCut K, s.a.family = G ∧ AtlasLocal s.a ∧
      s.a.rank = Strat22.size G ∧ dominates s.a s.n ∧
      s.a.r ≤ target.1 ∧ s.a.d ≤ target.2 := by
  obtain ⟨a,e,t,r⟩ := attained good
  obtain ⟨s,eq,ok⟩ := build a e t r
  subst a
  rw [← r] at bound
  exact ⟨s,e,t,r,ok,bound.1,bound.2⟩

theorem SourceCut.replace_minimal {G : GeometricFamily K} (s t : SourceCut K)
    (rs : s.a.rank = Strat22.size G) (et : t.a.family = G) (ht : AtlasLocal t.a) :
    (t.a.r ≤ s.a.r ∧ t.a.d ≤ s.a.d) ↔ t.a.rank = Strat22.size G := by
  have low := least t.a et ht
  constructor
  · intro h
    rw [← rs] at low ⊢
    exact Prod.ext (le_antisymm h.1 low.1) (le_antisymm h.2 low.2)
  · intro rt
    have eq : t.a.rank = s.a.rank := rt.trans rs.symm
    exact ⟨le_of_eq (congrArg Prod.fst eq),le_of_eq (congrArg Prod.snd eq)⟩

#print axioms SourceCut.choose_minimal
#print axioms SourceCut.replace_minimal
end Q473Plus.Effect.FiniteProof
