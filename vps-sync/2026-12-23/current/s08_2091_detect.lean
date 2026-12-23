import Mathlib

namespace Q473.X2091
open LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

inductive Balanced {A : Type*} [LieRing A] : ℕ → A → Prop where
  | leaf (x : A) : Balanced 0 x
  | node {d : ℕ} {x y : A} : Balanced d x → Balanced d y → Balanced (d + 1) ⁅x,y⁆

theorem Balanced.mem (k : Type*) [Field k] [LieAlgebra k L]
    {d : ℕ} {x : L} (h : Balanced d x) : x ∈ derivedSeries k L d := by
  induction h with
  | leaf x => exact LieSubmodule.mem_top x
  | node _ _ hx hy =>
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ]
    exact LieSubmodule.lie_mem_lie hx hy

-- The source may in particular be the chosen model of sl₂.
theorem detect {S I : Type*} [LieRing S] [LieAlgebra K S]
    (b : Module.Basis I K S) (l : L →ₗ[K] K) {N : ℕ} {v : L}
    (hv : Balanced N v) (hne : l v ≠ 0)
    (span : (derivedSeries K L N).toSubmodule =
      ⨆ f : S →ₗ⁅K⁆ L, LinearMap.range f.toLinearMap) :
    ∃ (f : S →ₗ⁅K⁆ L) (i : I) (u : K), l (f (b i)) ≠ 0 ∧ l (f (b i)) * u = 1 := by
  have witness : ∃ (f : S →ₗ⁅K⁆ L) (i : I), l (f (b i)) ≠ 0 := by
    by_contra! vanish
    have bound : (derivedSeries K L N).toSubmodule ≤ LinearMap.ker l := by
      rw [span]
      refine iSup_le fun f => ?_
      have zero : l.comp f.toLinearMap = 0 := by
        apply b.ext
        intro i
        exact vanish f i
      rintro _ ⟨x, rfl⟩
      exact LinearMap.mem_ker.mpr (DFunLike.congr_fun zero x)
    exact hne (LinearMap.mem_ker.mp (bound (Balanced.mem K hv)))
  obtain ⟨f, i, hi⟩ := witness
  exact ⟨f, i, _, hi, mul_inv_cancel₀ hi⟩

end Q473.X2091

