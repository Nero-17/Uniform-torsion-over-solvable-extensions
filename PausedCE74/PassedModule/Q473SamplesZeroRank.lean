import AtlasStrat22Rank

namespace Q473Plus.Effect.FiniteProof.Strat22
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked

theorem zeroRankNoChild {K : Type} [Field K] {G : GeometricFamily K}
    (zero : size G = (0,0)) {a : Ranked K} (rank : a.rank = size G)
    (b : Smaller Ranked.rank a) (loc : AtlasLocal b.val) : False := by
  have lt := (smaller rank b rfl loc).2
  rw [zero] at lt
  have hmin : ∀ p q : ℕ × ℕ, Prod.Lex (· < ·) (· < ·) p q → q = (0, 0) → False := by
    intro p q h
    cases h <;> intro heq <;> cases heq <;> omega
  exact hmin _ _ lt rfl

#print axioms zeroRankNoChild
end Q473Plus.Effect.FiniteProof.Strat22
