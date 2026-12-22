import SearchLift21Read
namespace Q473Plus.Effect.FiniteProof.Lift19
open Atlas Atlas.Query Extend19 Leaf19
variable {T V K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def Raw21 (E G : List (MvPolynomial T K)) (w : T → Ω) : Prop :=
  (∀ p ∈ E, MvPolynomial.aeval w p = 0) ∧ (∀ p ∈ G, MvPolynomial.aeval w p ≠ 0)

theorem rows21_spec (c : ℕ → K) (E G : List (EquationCode T)) (j : T → V) (w : V → Ω) :
    holds id (rowsAt c E G j) w ↔
      Raw21 (E.map (decodeEquation c)) (G.map (decodeEquation c)) (w ∘ j) := by
  rw [rowsAt, holds_rename, holds, equations_spec (0 : K) 1 c id rfl rfl, opensList_spec]
  simp [Raw21]

#print axioms rows21_spec
end Q473Plus.Effect.FiniteProof.Lift19
