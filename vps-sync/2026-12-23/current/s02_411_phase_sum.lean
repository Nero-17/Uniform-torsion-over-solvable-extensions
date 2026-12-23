import Mathlib

open Filter Topology

namespace Q473.Phase411

theorem phase_sum {K E I : Type*} [NormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] [Fintype I] (π : K) (hπ : ‖π‖ < 1)
    (v : I → E) (d : I → ℕ → ℕ) (c : I → Option ℕ)
    (stable : ∀ i m, c i = some m → ∀ᶠ n in atTop, d i n = m)
    (escape : ∀ i, c i = none → Tendsto (d i) atTop atTop) :
    Tendsto (fun n => ∑ i, π ^ (d i n) • v i) atTop
      (𝓝 (∑ i, (c i).elim (0 : E) (fun m => π ^ m • v i))) := by
  apply tendsto_finsetSum
  intro i _
  cases h : c i with
  | none =>
    have hp : Tendsto (fun n => π ^ (d i n)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hπ).comp (escape i h)
    have hv : Tendsto (fun _ : ℕ => v i) atTop (𝓝 (v i)) := tendsto_const_nhds
    simpa using hp.smul hv
  | some m =>
    change Tendsto (fun n => π ^ (d i n) • v i) atTop (𝓝 (π ^ m • v i))
    apply tendsto_const_nhds.congr'
    filter_upwards [stable i m h] with n hn
    simp [hn]

end Q473.Phase411
