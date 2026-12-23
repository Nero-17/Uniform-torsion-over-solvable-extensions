import Mathlib

namespace Q473.CE74.Hyperplane2520
open Module Filter

theorem restriction_bound {U V H P : Type} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup H] [AddCommGroup P] [Module ℂ U] [Module ℂ V] [Module ℂ H]
    [Module ℂ P] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ H] [FiniteDimensional ℂ P]
    (i : U →ₗ[ℂ] V) (res : V →ₗ[ℂ] H) (cmp : H →ₗ[ℂ] P)
    (hi : Function.Injective i) (he : LinearMap.range i = LinearMap.ker res)
    (hc : Function.Injective cmp) :
    finrank ℂ U ≤ finrank ℂ V ∧ finrank ℂ V ≤ finrank ℂ U + finrank ℂ P := by
  have h := res.finrank_range_add_finrank_ker
  rw [← he, LinearMap.finrank_range_of_inj hi] at h
  have hle := (Submodule.finrank_le (LinearMap.range res)).trans
    (LinearMap.finrank_le_finrank_of_injective hc)
  omega

theorem both_twists (r : ℕ)
    (L M R H J P : ℕ → Type)
    [∀ m, AddCommGroup (L m)] [∀ m, Module ℂ (L m)] [∀ m, FiniteDimensional ℂ (L m)]
    [∀ m, AddCommGroup (M m)] [∀ m, Module ℂ (M m)] [∀ m, FiniteDimensional ℂ (M m)]
    [∀ m, AddCommGroup (R m)] [∀ m, Module ℂ (R m)] [∀ m, FiniteDimensional ℂ (R m)]
    [∀ m, AddCommGroup (H m)] [∀ m, Module ℂ (H m)] [∀ m, FiniteDimensional ℂ (H m)]
    [∀ m, AddCommGroup (J m)] [∀ m, Module ℂ (J m)] [∀ m, FiniteDimensional ℂ (J m)]
    [∀ m, AddCommGroup (P m)] [∀ m, Module ℂ (P m)] [∀ m, FiniteDimensional ℂ (P m)]
    (lo : ∀ m, L m →ₗ[ℂ] M m) (hi : ∀ m, M m →ₗ[ℂ] R m)
    (res : ∀ m, M m →ₗ[ℂ] H m) (resPlus : ∀ m, R m →ₗ[ℂ] J m)
    (cmp : ∀ m, H m →ₗ[ℂ] P m) (cmpPlus : ∀ m, J m →ₗ[ℂ] P m)
    (exactLo : ∀ m, Function.Injective (lo m) ∧ LinearMap.range (lo m) = LinearMap.ker (res m))
    (exactHi : ∀ m, Function.Injective (hi m) ∧ LinearMap.range (hi m) = LinearMap.ker (resPlus m))
    (compare : ∀ᶠ m in atTop, Function.Injective (cmp m) ∧ Function.Injective (cmpPlus m))
    (ample : ∃ C : ℕ, ∀ᶠ m in atTop, finrank ℂ (P m) ≤ C * m ^ (r - 1)) :
    ∃ C : ℕ, ∀ᶠ m in atTop,
      finrank ℂ (M m) - finrank ℂ (L m) ≤ C * m ^ (r - 1) ∧
      finrank ℂ (R m) - finrank ℂ (M m) ≤ C * m ^ (r - 1) := by
  obtain ⟨C, bound⟩ := ample
  refine ⟨C, ?_⟩
  filter_upwards [compare, bound] with m h b
  have a := restriction_bound (lo m) (res m) (cmp m) (exactLo m).1 (exactLo m).2 h.1
  have d := restriction_bound (hi m) (resPlus m) (cmpPlus m) (exactHi m).1 (exactHi m).2 h.2
  omega

end Q473.CE74.Hyperplane2520
