import Mathlib

open scoped nonZeroDivisors
open Module

namespace Q473.CE74.Lattice2309

/-- Localize a single integral basis. Determining the index size before
returning it avoids making an unrelated choice of a field basis. -/
theorem lattice_rank (R K O L : Type*)
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing O] [IsDomain O] [Algebra R O]
    [Module.Finite R O] [Module.IsTorsionFree R O]
    [Field L] [Algebra O L] [IsFractionRing O L]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R O L]
    [IsLocalization (Algebra.algebraMapSubmonoid O R⁰) L] :
    ∃ (b : Basis (Fin (finrank K L)) R O) (c : Basis (Fin (finrank K L)) K L),
      (∀ i, c i = algebraMap O L (b i)) ∧
      ∀ x : O, ∀ i, c.repr (algebraMap O L x) i = algebraMap R K (b.repr x i) := by
  obtain ⟨n, b⟩ : Σ n : ℕ, Basis (Fin n) R O := Module.basisOfFiniteTypeTorsionFree'
  have hn : finrank K L = n := by
    rw [Module.finrank_eq_card_basis (b.localizationLocalization K R⁰ L), Fintype.card_fin]
  subst n
  refine ⟨b, b.localizationLocalization K R⁰ L, ?_, ?_⟩
  · intro i
    exact Basis.localizationLocalization_apply K R⁰ L b i
  · intro x i
    exact Basis.localizationLocalization_repr_algebraMap K R⁰ L b x i

end Q473.CE74.Lattice2309
