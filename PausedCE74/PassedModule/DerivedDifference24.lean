import Mathlib
namespace Q473Plus.Lie.Grid.Model
open Matrix Filter Topology
variable {p d : ℕ} [Fact p.Prime]

theorem scaled_ann_cancel24 (X : Matrix (Fin d) (Fin d) ℤ_[p]) (x : Fin d → ℤ_[p])
    (m : ℕ) (ann : ((p : ℤ_[p]) ^ m • X) *ᵥ x = 0) : X *ᵥ x = 0 := by
  rw [Matrix.smul_mulVec] at ann
  have hp : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact (smul_eq_zero.mp ann).resolve_left (pow_ne_zero _ hp)

theorem derived_difference_ann24
    (D : Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (x : Fin d → ℤ_[p]) (fixed : ∀ u ∈ D, u.val *ᵥ x = x)
    (X : Matrix (Fin d) (Fin d) ℤ_[p])
    (A : ℕ → Matrix (Fin d) (Fin d) ℤ_[p])
    (approx : ∀ m : ℕ, ∃ u ∈ D, ∃ r : ℕ, u.val - 1 = (p : ℤ_[p]) ^ r • A m)
    (lim : Tendsto A atTop (𝓝 X)) : X *ᵥ x = 0 := by
  have kills : ∀ m, A m *ᵥ x = 0 := by
    intro m
    obtain ⟨u, hu, r, he⟩ := approx m
    apply scaled_ann_cancel24 (A m) x r
    rw [← he, Matrix.sub_mulVec, Matrix.one_mulVec, fixed u hu, sub_self]
  have cont : Continuous (fun Y : Matrix (Fin d) (Fin d) ℤ_[p] => Y *ᵥ x) := by
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have h := (cont.tendsto X).comp lim
  change Tendsto (fun m => A m *ᵥ x) atTop (𝓝 (X *ᵥ x)) at h
  simp only [kills] at h
  exact tendsto_nhds_unique h tendsto_const_nhds
end Q473Plus.Lie.Grid.Model
