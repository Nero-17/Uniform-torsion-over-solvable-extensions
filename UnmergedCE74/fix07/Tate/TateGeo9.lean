import Q473Plus.CompactGenerators
import Mathlib

namespace Q473Plus

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

/-- A continuous integral representation of the absolute Galois group
has compact image and admits finitely many topological generators. -/
theorem galoisImageGenerators9
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →*
      Matrix.GeneralLinearGroup I ℤ_[p]) (hρ : Continuous ρ) :
    CompactSpace ρ.range ∧
      ∃ T : Finset ρ.range, Dense (Subgroup.closure (T : Set ρ.range) : Set ρ.range) := by
  have h : IsCompact (ρ.range : Set (Matrix.GeneralLinearGroup I ℤ_[p])) := by
    change IsCompact (Set.range ρ)
    exact isCompact_range hρ
  letI : CompactSpace ρ.range := isCompact_iff_compactSpace.mp h
  exact ⟨inferInstance, compact_generators ρ.range⟩

end Q473Plus

