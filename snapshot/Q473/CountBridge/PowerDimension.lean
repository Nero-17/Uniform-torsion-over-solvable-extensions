import Q473.CountBridge.FiniteDimension
import Q473.CountBridge.Power

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Q473.CountBridge

universe u

variable {X B : Scheme.{u}}

theorem power_finite_type (x : X ⟶ B) [LocallyOfFiniteType x] [QuasiCompact x] (n : ℕ) :
    LocallyOfFiniteType (base x n) ∧ QuasiCompact (base x n) := by
  induction n with
  | zero =>
    change LocallyOfFiniteType (𝟙 B) ∧ QuasiCompact (𝟙 B)
    exact ⟨inferInstance, inferInstance⟩
  | succ n ih =>
    obtain ⟨hl, hq⟩ := ih
    change LocallyOfFiniteType (pullback.fst (base x n) x ≫ base x n) ∧
      QuasiCompact (pullback.fst (base x n) x ≫ base x n)
    exact ⟨inferInstance, inferInstance⟩

/-- Each fibre power of a finite type family over a finite type base has
finite dimension. The bound can depend on the number of factors. -/
theorem exists_power_dimension_bound {k : Type u} [Field k]
    (x : X ⟶ B) (β : B ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType x] [QuasiCompact x] [LocallyOfFiniteType β] [QuasiCompact β]
    (n : ℕ) : ∃ d : ℕ, topologicalKrullDim (power x n) < d := by
  obtain ⟨hl, hq⟩ := power_finite_type x n
  obtain ⟨d, hd⟩ := exists_scheme_dimension_bound (base x n ≫ β)
  exact ⟨d + 1, hd.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self d))⟩

end Q473.CountBridge
