import Q473Plus.Effect.ChartGeneratedMove

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {Ω : Type} [Field Ω] {r : ℕ}

theorem chart_truncation_power (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)) (d : ℕ)
    (trunc : ∀ n ≥ d, ∀ f ∈ P, f.IsHomogeneous n → f ∈ degreeSpan P d)
    (n : ℕ) (f : MvPolynomial (Fin 1 × Fin r) Ω) (hf : f ∈ P)
    (hom : f.IsHomogeneous n) (j : Fin 1 × Fin r) :
    X j ^ d * f ∈ degreeSpan P d := by
  apply trunc (d + n) (Nat.le_add_right d n) _ (P.mul_mem_left _ hf)
  have hx : (X (R := Ω) j ^ d).IsHomogeneous d := by
    simpa using (isHomogeneous_X Ω j).pow d
  exact hx.mul hom

end Q473Plus.Effect.Atlas.Query

