import Mathlib

namespace Q473.GenericDual2520
open Filter

variable {R M K : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.IsTorsionFree R M] [Field K] {d : ℕ}

/-- Common twist for the finitely many generic dual coordinates.
The generic restriction has torsion kernel by localization. -/
theorem commonTwist
    (N : ℕ → Type*) [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]
    [Module R K] (atGeneric : M →ₗ[R] (Fin d → K))
    (torsion : ∀ x, atGeneric x = 0 → ∃ c : R, c ≠ 0 ∧ c • x = 0)
    (read : ∀ n, N n →ₗ[R] K)
    (extend : ∀ i : Fin d, ∀ᶠ n in atTop, ∃ f : M →ₗ[R] N n,
      ∀ x, read n (f x) = atGeneric x i) :
    ∀ᶠ n in atTop, ∃ f : M →ₗ[R] (Fin d → N n), Function.Injective f ∧
      ∀ x i, read n (f x i) = atGeneric x i := by
  filter_upwards [eventually_all.mpr extend] with n hn
  choose f hf using hn
  refine ⟨LinearMap.pi f, ?_, fun x i => hf i x⟩
  intro x y hxy
  have hz : atGeneric (x - y) = 0 := by
    funext i
    have he : f i x = f i y := congrFun hxy i
    rw [map_sub, Pi.sub_apply, ← hf i x, ← hf i y, he, sub_self, Pi.zero_apply]
  obtain ⟨c, hc, hx⟩ := torsion _ hz
  exact sub_eq_zero.mp ((smul_eq_zero.mp hx).resolve_left hc)

end Q473.GenericDual2520