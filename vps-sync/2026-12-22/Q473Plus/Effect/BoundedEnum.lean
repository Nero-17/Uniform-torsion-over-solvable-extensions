import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.EquivFin
namespace Q473Plus.Effect.Atlas.Query

theorem exists_bounded_enum (J : Type) [Finite J] (d : ℕ) :
    ∃ a : ℕ, Nonempty (Fin a ≃ {s : J →₀ ℕ // s.degree ≤ d}) := by
  letI := (Finsupp.finite_of_degree_le (σ := J) d).fintype
  exact ⟨_, ⟨(Fintype.equivFin {s : J →₀ ℕ // s.degree ≤ d}).symm⟩⟩

#print axioms exists_bounded_enum
end Q473Plus.Effect.Atlas.Query
