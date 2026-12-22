import Q473Plus.Effect.ChartRelation

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p r t : ℕ}

def nondegenerateChart (one : R) (g : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin r)) :
    Query R (Fin p) :=
  .all r (.imp
    (chartRelation one g (fun i : Fin r => .var i) (fun i => .var (.inl i)) Sum.inr)
    (.atom (matrixAll one fun i : Fin r => .zero (.var (.inl i)))))

theorem nondegenerateChart_spec [IsAlgClosed Ω] (c : R → k) (one : R)
    (g : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin r)) (x : Fin p → Ω) :
    holds c (nondegenerateChart one g) x ↔ ∀ u : Fin r → Ω,
      (∑ j, u j • MvPolynomial.X ((0 : Fin 1), j)) ∈ coneIdeal c g x → ∀ i, u i = 0 := by
  rw [nondegenerateChart, holds]
  apply forall_congr'
  intro u
  rw [holds, chartRelation_spec, holds, matrixAll_spec]
  simp [Formula.poly, Test.holds, Function.comp_def]

end Q473Plus.Effect.Atlas.Query

