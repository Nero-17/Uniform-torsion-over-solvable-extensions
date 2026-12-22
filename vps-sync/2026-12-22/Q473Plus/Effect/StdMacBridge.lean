import Q473Plus.Effect.StdMacRank
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial Module
variable {Ω : Type} [Field Ω]

def MacaulayPersistence (Ω : Type) [Field Ω] (r d q : ℕ) (H : ℕ → ℕ) : Prop :=
  ∀ v : Fin (chartCount r d) × Fin (chartCount r d) → Ω,
    (∃ D : Submodule Ω (Fin (chartCount r d) → Ω),
      chartNormal (firstChartCode (q := q)) D (fun i j => v (i,j))) →
    (finrank Ω (Submodule.span Ω (Set.range (macProducts r d v))) + H (d+1) ≤ chartCount r (d+1) ↔
      ∃ U, HilbertLift (Ideal.span (Set.range (macRelation r d v))) U d H)

theorem gotzmann_of_persistence (r d q : ℕ) (H : ℕ → ℕ)
    (B : MacaulayPersistence Ω r d q H) : GotzmannCriterion Ω r d q H := by
  intro L basis v normal
  have eq (i : Fin (chartCount r d)) :
      (L (Pi.single i 1)).val = monomial (macExp r d i) 1 :=
    (basis i).trans (chart_monomial_rename (macExp r d i))
  simp only [macRank,eq]
  exact B v normal
end Q473Plus.Effect.RankTables.StandardChart

