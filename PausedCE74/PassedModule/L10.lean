import K10
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Q473Plus.Audit
open Matrix

/-- The trace determinant pays for two factors of the inclusion determinant.
The multiplication map is written in the basis of the larger order. -/
theorem l10_trace_action {R ι V : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module R V]
    (B G : Matrix ι ι R) (T : Submodule R V)
    (act : (ι → R) →ₗ[R] Module.End R V)
    (unit : ∃ e, act e = LinearMap.id)
    (stable : ∀ y : ι → R, ∀ t ∈ T, act (B *ᵥ y) t ∈ T) :
    B.det ^ 2 ∣ (B.transpose * G * B).det ∧
    T ≤ Submodule.span R {v : V | ∃ m : ι → R, ∃ t ∈ T, act m t = v} ∧
    ∀ v ∈ Submodule.span R {w : V | ∃ m : ι → R, ∃ t ∈ T, act m t = w},
      B.det • v ∈ T := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨G.det, ?_⟩
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, pow_two]
    ac_rfl
  · obtain ⟨e, he⟩ := unit
    intro t ht
    apply Submodule.subset_span
    exact ⟨e, t, ht, by rw [he]; rfl⟩
  · intro v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨m, t, ht, rfl⟩ := hw
      obtain ⟨y, hy⟩ := k10_lattice_image B B.det (dvd_refl _) m
      change B *ᵥ y = B.det • m at hy
      have h := stable y t ht
      rw [hy, map_smul] at h
      exact h
    | zero => rw [smul_zero]; exact T.zero_mem
    | add x y _ _ hx hy => rw [smul_add]; exact T.add_mem hx hy
    | smul a x _ hx => rw [smul_comm B.det a x]; exact T.smul_mem a hx

end Q473Plus.Audit
