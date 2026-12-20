import Mathlib

namespace Q473Plus.Hilbert

/-- The two estimates on rational sections reduce to checking the
coordinate vectors and a generating family on each affine chart. -/
theorem frame_of_charts {K : Type} [Field K] [Algebra ℂ K]
    {V : Type} [AddCommGroup V] [Module ℂ V] {d : ℕ}
    (read : V →ₗ[ℂ] (Fin d → K))
    (L U : Submodule ℂ K) {I : Type} (R : I → Subalgebra ℂ K)
    (M : ∀ i, Submodule (R i) (Fin d → K))
    (glue : ∀ f, f ∈ LinearMap.range read ↔ ∀ i, f ∈ M i)
    (a b : I → K)
    (lower : ∀ x ∈ L, ∀ i, ∃ c : R i, x = c.val * a i)
    (upper : ∀ x : K, (∀ i, b i * x ∈ R i) → x ∈ U)
    (columns : ∀ i j, Pi.single j (a i) ∈ M i)
    (gen : I → Set (Fin d → K))
    (span : ∀ i, M i = Submodule.span (R i) (gen i))
    (rows : ∀ i, ∀ v ∈ gen i, ∀ j, b i * v j ∈ R i) :
    (∀ f : Fin d → K, (∀ j, f j ∈ L) → f ∈ LinearMap.range read) ∧
    (∀ v j, read v j ∈ U) := by
  classical
  constructor
  · intro f hf
    apply (glue f).mpr
    intro i
    choose c hc using fun j => lower (f j) (hf j) i
    have he : f = ∑ j, c j • (Pi.single j (a i) : Fin d → K) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · rw [Pi.smul_apply, Pi.single_eq_same]
        exact hc j
      · intro k _ h
        rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm h), smul_zero]
      · simp
    rw [he]
    exact (M i).sum_mem fun j _ => (M i).smul_mem _ (columns i j)
  · intro v j
    apply upper
    intro i
    have hv := (glue (read v)).mp ⟨v,rfl⟩ i
    rw [span i] at hv
    generalize read v = w at hv ⊢
    induction hv using Submodule.span_induction with
    | mem x hx => exact rows i x hx j
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Pi.add_apply, mul_add]
      exact (R i).add_mem hx hy
    | smul c x _ hx =>
      change b i * (c.val * x j) ∈ R i
      rw [mul_left_comm]
      exact (R i).mul_mem c.property hx

end Q473Plus.Hilbert
