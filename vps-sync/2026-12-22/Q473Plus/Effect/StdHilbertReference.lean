import Q473Plus.Effect.StdMacSpan
import Q473Plus.Effect.StdGotzmannTheta
import Q473Plus.Effect.StdHilbertLift
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas.Query MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra

def RealizableHilbert (Ω : Type) [Field Ω] (r : ℕ) (P : Polynomial ℚ) : Prop :=
  ∃ U : Ideal (MvPolynomial (Fin 1 × Fin r) Ω), U ≠ ⊤ ∧
    U.IsHomogeneous (homogeneousSubmodule (Fin 1 × Fin r) Ω) ∧
    (∀ f, (∀ j, ∃ n : ℕ, X j ^ n * f ∈ U) → f ∈ U) ∧
    ∃ t, ∀ n ≥ t,
      (finrank Ω ↥(U.restrictScalars Ω ⊓ homogeneousSubmodule (Fin 1 × Fin r) Ω n) : ℚ) +
        P.eval (n : ℚ) = (chartCount r n : ℚ)

structure HilbertReference (Ω : Type) [Field Ω] : Prop where
  expansion : ∀ (r : ℕ) (P : Polynomial ℚ), RealizableHilbert Ω r P →
    ∃ l, GotzmannExpansion P l
  persistence : ∀ (r : ℕ) (P : Polynomial ℚ), RealizableHilbert Ω r P →
    ∀ l, GotzmannExpansion P l → ∀ d : ℕ, l.length = d →
    ∀ W : Submodule Ω (MvPolynomial (Fin 1 × Fin r) Ω),
      W ≤ homogeneousSubmodule (Fin 1 × Fin r) Ω d →
      (finrank Ω W : ℚ) + P.eval (d : ℚ) = (chartCount r d : ℚ) →
      (finrank Ω (timesVariables W) : ℚ) + P.eval ((d+1 : ℕ) : ℚ) ≤ (chartCount r (d+1) : ℚ) →
      ∃ U : Ideal (MvPolynomial (Fin 1 × Fin r) Ω), U ≠ ⊤ ∧
        U.IsHomogeneous (homogeneousSubmodule (Fin 1 × Fin r) Ω) ∧
        (∀ n ≥ d, (finrank Ω ↥(U.restrictScalars Ω ⊓ homogeneousSubmodule (Fin 1 × Fin r) Ω n) : ℚ)
          + P.eval (n : ℚ) = (chartCount r n : ℚ)) ∧
        W = U.restrictScalars Ω ⊓ homogeneousSubmodule (Fin 1 × Fin r) Ω d ∧
        (∀ n ≥ d, ∀ f ∈ U, f.IsHomogeneous n → f ∈ Ideal.span (W : Set _)) ∧
        (∀ f, (∀ j, ∃ n : ℕ, X j ^ n * f ∈ U) → f ∈ U)
end Q473Plus.Effect.RankTables.StandardChart

