import AtlasStrat23Support
import CommonSourceCut

namespace Q473Plus.Effect.FiniteProof
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked Strat22 Extend19
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]

theorem SourceCut.rank_eq_size (s : SourceCut K) (G : GeometricFamily K)
    (same : s.a.family = G) (localA : AtlasLocal s.a) :
    s.a.rank = Strat22.size G ↔
      ∀ b : Ranked K, b.family = G → AtlasLocal b → s.a.r ≤ b.r ∧ s.a.d ≤ b.d := by
  constructor
  · intro eq b hb tb
    have h := least b hb tb
    rw [← eq] at h
    exact h
  · intro minimal
    obtain ⟨b,hb,tb,eq⟩ := attained (G := G) ⟨s.a,same,localA⟩
    have top := minimal b hb tb
    have low := least s.a same localA
    rw [← eq] at low ⊢
    exact Prod.ext (le_antisymm top.1 low.1) (le_antisymm top.2 low.2)

theorem SourceCut.table_rank_le {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)]
    (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (u a : wideNode J D) (s : SourceCut (F u.2.1))
    (eq : s.a.rank = Strat22.size (Strat23Support.tableFamily J F cs f N u))
    (bound : Strat22.size (Strat23Support.tableFamily J F cs f N u) ≤
      Strat22.size (Strat23Support.tableFamily J F cs f N a)) :
    s.a.r ≤ (Strat22.size (Strat23Support.tableFamily J F cs f N a)).1 ∧
    s.a.d ≤ (Strat22.size (Strat23Support.tableFamily J F cs f N a)).2 := by
  rw [← eq] at bound
  exact ⟨bound.1,bound.2⟩

#print axioms SourceCut.rank_eq_size
#print axioms SourceCut.table_rank_le
end Q473Plus.Effect.FiniteProof
