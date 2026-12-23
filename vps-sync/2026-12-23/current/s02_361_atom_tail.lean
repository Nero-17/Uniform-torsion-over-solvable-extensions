import Q473Plus.Exact.AtomStates
import s02_383_atom_filtration

namespace Q473Plus.Exact.AtomFiltration383
open Filter Topology Module

variable {p : ℕ} [Fact p.Prime] {W : Type} [NormedRing W]
  [NormedAlgebra ℚ_[p] W] [Module ℤ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
  [IsUltrametricDist W] [CompleteSpace W]
  {A R : Type*} [LieRing A] [LieAlgebra ℚ_[p] A]
  [LieAlgebra.IsSemisimple ℚ_[p] A] [Fintype (SimpleIndex ℚ_[p] A)]
  [Fintype R] [FiniteDimensional ℚ_[p] W] {S : Submodule ℚ_[p] W}
  (E : A ≃ₗ[ℚ_[p]] S) (b : Basis R ℚ_[p] S)

local notation "Idx" => SimpleIndex ℚ_[p] A

set_option maxHeartbeats 1000000 in
theorem atom_tail361 (M : ℕ → Submodule ℤ_[p] W) (d : ℕ → Idx → ℤ)
    (G : ℕ → Submodule ℤ_[p] S)
    (restore : ∀ᶠ n in atTop, M n =
      ((G n).map (transportScale E fun i => (p : ℚ_[p]) ^ d n i)).map
        (S.subtype.restrictScalars ℤ_[p]))
    (box : ∀ n x, x ∈ G n → ∀ i j, ‖atomCoord E b i j x‖ ≤ 1)
    (diverge : ∀ i (c : ℚ), ∃ k, ∀ n ≥ k, c < (d n i : ℚ)) :
    ∃ N : ℕ,
      (∀ U ∈ 𝓝 (0 : W), ∀ᶠ h in atTop, (M (N+h) : Set W) ⊆ U) ∧
      (∀ i, Tendsto (fun h => d (N+h) i) atTop atTop) ∧
      (∀ h i, ∀ x ∈ M (N+h), x ∈ F E b i (d (N+h) i)) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 restore
  have grow (i : Idx) : Tendsto (fun h => d (N+h) i) atTop atTop := by
    apply tendsto_atTop.2
    intro z
    obtain ⟨k,hk⟩ := diverge i z
    filter_upwards [eventually_ge_atTop k] with h hh
    have hz : z < d (N+h) i := by exact_mod_cast hk (N+h) (by omega)
    exact hz.le
  have liftX (h : ℕ) (x : W) (hx : x ∈ M (N+h)) :
      ∃ y : S, (y : W) = x ∧ ∀ i j,
        ‖atomCoord E b i j y‖ ≤ ‖(p : ℚ_[p]) ^ d (N+h) i‖ := by
    rw [hN (N+h) (by omega)] at hx
    obtain ⟨y,hy,hyx⟩ := hx
    refine ⟨y,hyx,?_⟩
    obtain ⟨z,hz,rfl⟩ := hy
    intro i j
    rw [coord_diag, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (box _ z hz i j)
  refine ⟨N,?_,grow,?_⟩
  · have decay (i : Idx) :
        Tendsto (fun h => ‖(p : ℚ_[p]) ^ d (N+h) i‖) atTop (𝓝 0) := by
      have hn : Tendsto (fun h => (d (N+h) i).toNat) atTop atTop := by
        apply tendsto_atTop.2
        intro k
        filter_upwards [(grow i).eventually (eventually_ge_atTop (k : ℤ))] with h hh
        change (k : ℤ) ≤ d (N+h) i at hh
        omega
      have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (norm_nonneg (p : ℚ_[p])) (Padic.norm_p_lt_one (p := p))).comp hn
      apply ht.congr'
      filter_upwards [(grow i).eventually (eventually_ge_atTop (0 : ℤ))] with h hh
      change 0 ≤ d (N+h) i at hh
      change ‖(p : ℚ_[p])‖ ^ (d (N+h) i).toNat = _
      rw [← norm_pow, ← zpow_natCast, Int.toNat_of_nonneg hh]
    let bound := fun h : ℕ => ∑ i : Idx, ∑ j : R,
      ‖(p : ℚ_[p]) ^ d (N+h) i‖ * ‖b j‖
    have lim : Tendsto bound atTop (𝓝 0) := by
      have ht : Tendsto bound atTop (𝓝 (∑ _i : Idx, ∑ j : R, (0 : ℝ) * ‖b j‖)) :=
        tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
          (decay i).mul_const ‖b j‖
      simpa using ht
    intro U hU
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hU
    filter_upwards [lim.eventually (gt_mem_nhds hr)] with h hh
    intro x hx
    obtain ⟨y,rfl,hy⟩ := liftX h x hx
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    change ‖y‖ < r
    apply lt_of_le_of_lt _ (show bound h < r from hh)
    have recY : y = ∑ i : Idx, E (atomProj i (E.symm y)) := by
      rw [← map_sum, atom_sum, E.apply_symm_apply]
    conv_lhs => rw [recY]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    let z := E (atomProj i (E.symm y))
    change ‖z‖ ≤ ∑ j : R, ‖(p : ℚ_[p]) ^ d (N+h) i‖ * ‖b j‖
    conv_lhs => rw [← b.sum_repr z]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hy i j) (norm_nonneg _)
  · intro h i x hx
    obtain ⟨y,rfl,hy⟩ := liftX h x hx
    exact (mem_iff E b i _ y).mpr (hy i)

#print axioms atom_tail361
end Q473Plus.Exact.AtomFiltration383
