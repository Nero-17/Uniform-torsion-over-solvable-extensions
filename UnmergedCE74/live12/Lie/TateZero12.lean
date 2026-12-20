import TateTower12
import Q473.Limit.Rational
namespace Q473Plus.Lie.Grid.Model
open Matrix Filter Topology

theorem tateSeparated12 {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]}
    (h : ∀ n : ℕ, 0 < n → PadicInt.toZModPow n x = PadicInt.toZModPow n y) : x = y := by
  have tp : Tendsto (fun k : ℕ => (p : ℚ_[p])^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  let j := algebraMap ℤ_[p] ℚ_[p]
  have cj : Continuous j := by
    change Continuous (fun z : ℤ_[p] => (z : ℚ_[p]))
    exact continuous_subtype_val
  have lim : Tendsto (fun _ : ℕ => j (x-y)) atTop (𝓝 0) := by
    intro W hW
    have ev := Q473.Limit.eventually_pow_smul_subset_of_isCompact (isCompact_range cj) tp W hW
    change ∀ᶠ k : ℕ in atTop, j (x-y) ∈ W
    filter_upwards [ev, eventually_gt_atTop 0] with k hk hk0
    have hd : (p : ℤ_[p])^k ∣ x-y := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
        map_sub, sub_eq_zero]
      exact h k hk0
    obtain ⟨z,hz⟩ := hd
    apply hk
    refine ⟨j z,⟨z,rfl⟩,?_⟩
    dsimp only
    rw [hz,map_mul,map_pow,map_natCast,smul_eq_mul]
  have e : j (x-y) = 0 := tendsto_nhds_unique tendsto_const_nhds lim
  apply sub_eq_zero.mp
  apply Subtype.ext
  exact e

theorem tateZero12 {p g : ℕ} [Fact p.Prime] {T Γ : Type*} [AddCommGroup T]
    [Module ℤ_[p] T] [Group Γ]
    (B : Module.Basis (Fin (2*g)) ℤ_[p] T) (ρ : Γ →* (T ≃ₗ[ℤ_[p]] T))
    (H : Subgroup Γ) (none : ∀ x : T, (∀ s : H, ρ s.val x = x) → x = 0)
    (x : T)
    (fixed : ∀ n : ℕ, 0 < n → ∀ s : H,
      (LinearMap.toMatrix B B (ρ s.val).toLinearMap).map (PadicInt.toZModPow n) *ᵥ
        (fun j => PadicInt.toZModPow n (B.repr x j)) =
        (fun j => PadicInt.toZModPow n (B.repr x j))) :
    (∀ s : H, ρ s.val x = x) ∧ x = 0 ∧
    ¬ ∃ i, ∀ n : ℕ, 0 < n → PadicInt.toZModPow n (B.repr x i) ≠ 0 := by
  have lift : ∀ s : H, ρ s.val x = x := by
    intro s
    apply B.repr.injective
    apply Finsupp.ext
    intro i
    apply tateSeparated12
    intro n hn
    exact congrFun ((tateBasisReduction05 B ρ s.val n x).symm.trans (fixed n hn s)) i
  have e := none x lift
  refine ⟨lift,e,?_⟩
  rintro ⟨i,hi⟩
  exact hi 1 (by decide) (by simp [e])
end Q473Plus.Lie.Grid.Model
