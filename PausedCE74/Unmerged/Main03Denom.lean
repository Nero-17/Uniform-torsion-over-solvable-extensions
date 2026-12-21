import ExactFixedLattice254
import Mathlib

namespace Q473Plus.Exact
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
  [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]

private theorem main03_raise (N : Submodule ℤ_[p] V) {x : V} {m n : ℕ}
    (h : (p : ℤ_[p]) ^ m • x ∈ N) (le : m ≤ n) :
    (p : ℤ_[p]) ^ n • x ∈ N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [add_comm, pow_add, mul_smul]
  exact N.smul_mem _ h

theorem main03_clear_one (N : Submodule ℤ_[p] V) (x : V)
    (hx : x ∈ Submodule.span ℚ_[p] (N : Set V)) :
    ∃ n : ℕ, (p : ℤ_[p]) ^ n • x ∈ N := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨0, by simpa using (show y ∈ N from hy)⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ ih ik =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨n, hn⟩ := ik
    refine ⟨max m n, ?_⟩
    rw [smul_add]
    exact N.add_mem (main03_raise N hm (le_max_left _ _))
      (main03_raise N hn (le_max_right _ _))
  | smul c y _ ih =>
    obtain ⟨m, hm⟩ := ih
    have lim : Tendsto (fun k : ℕ => (p : ℚ_[p]) ^ k * c) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (show ‖(p : ℚ_[p])‖ < 1 from Padic.norm_p_lt_one)).mul
          (tendsto_const_nhds (x := c))
    obtain ⟨k, hk⟩ := (lim.eventually (Metric.ball_mem_nhds (0 : ℚ_[p])
      (show (0 : ℝ) < 1 by norm_num))).exists
    rw [Metric.mem_ball, dist_zero_right] at hk
    let u : ℤ_[p] := ⟨(p : ℚ_[p]) ^ k * c, hk.le⟩
    refine ⟨m+k, ?_⟩
    rw [pow_add, mul_smul, smul_comm ((p : ℤ_[p]) ^ m) ((p : ℤ_[p]) ^ k),
      smul_comm ((p : ℤ_[p]) ^ m) c]
    have scale (v : V) : (p : ℤ_[p]) ^ k • (c • v) = u • v := by
      rw [← IsScalarTower.algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ k), map_pow,
        map_natCast, ← mul_smul]
      change (algebraMap ℤ_[p] ℚ_[p] u) • v = u • v
      exact IsScalarTower.algebraMap_smul ℚ_[p] u v
    rw [scale]
    exact N.smul_mem _ hm

theorem main03_clear_lattice (L N : Submodule ℤ_[p] V) (fg : L.FG)
    (cover : Submodule.span ℚ_[p] (L : Set V) ≤ Submodule.span ℚ_[p] (N : Set V)) :
    ∃ a : ℕ, ∀ x ∈ L, (p : ℤ_[p]) ^ a • x ∈ N := by
  classical
  obtain ⟨s, hs⟩ := fg
  have each : ∀ y : ↥s, ∃ a : ℕ, (p : ℤ_[p]) ^ a • (y : V) ∈ N := by
    intro y
    apply main03_clear_one N
    apply cover
    apply Submodule.subset_span
    change (y : V) ∈ L
    rw [← hs]
    exact Submodule.subset_span y.property
  choose a ha using each
  refine ⟨Finset.univ.sup a, ?_⟩
  intro x hx
  rw [← hs] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    exact main03_raise N (ha ⟨y,hy⟩) (Finset.le_sup (f := a) (Finset.mem_univ _))
  | zero => simp
  | add y z _ _ ih ik => rw [smul_add]; exact N.add_mem ih ik
  | smul c y _ ih => rw [smul_comm]; exact N.smul_mem c ih

theorem main03_fixed_lattice_254 (B : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V)
    (L : ℕ → Submodule ℤ_[p] V) (fg : (L 0).FG)
    (perfect : Submodule.span ℚ_[p] (L 0 : Set V) ≤
      Submodule.span ℚ_[p] (bracketSpan B (L 0) : Set V))
    (derived : ∀ i, L (i+1) = bracketSpan B (L i)) :
    ∃ a : ℕ, ∀ i : ℕ, ∀ x ∈ L 0, (p : ℤ_[p]) ^ (a * (2 ^ i - 1)) • x ∈ L i := by
  obtain ⟨a, base⟩ := main03_clear_lattice (L 0) (bracketSpan B (L 0)) fg perfect
  exact ⟨a, fixed_lattice_derived_power_254 B L (p : ℤ_[p]) a base
    (fun i => (derived i).ge)⟩

end Q473Plus.Exact


