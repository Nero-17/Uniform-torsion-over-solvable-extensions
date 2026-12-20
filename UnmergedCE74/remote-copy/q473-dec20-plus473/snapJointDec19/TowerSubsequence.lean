import TowerField

open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

theorem volume_realizing_subsequence (a : ℕ → ℝ) (v : ℝ)
    (upper : ∀ t : ℝ, v < t → ∀ᶠ k in atTop, a k ≤ t)
    (lower : ∀ t : ℝ, t < v → ∀ N : ℕ, ∃ k ≥ N, t < a k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => a (φ k)) atTop (𝓝 v) := by
  have chooseTerm : ∀ n N : ℕ, ∃ k ≥ N, v - ((n : ℝ) + 1)⁻¹ < a k := by
    intro n N
    exact lower _ (sub_lt_self _ (by positivity)) N
  choose nextTerm large near using chooseTerm
  let φ : ℕ → ℕ := Nat.rec (nextTerm 0 0) (fun n i => nextTerm (n+1) (i+1))
  have mono : StrictMono φ := strictMono_nat_of_lt_succ fun n =>
    show φ n + 1 ≤ nextTerm (n+1) (φ n + 1) from large _ _
  have approx : ∀ n : ℕ, v - ((n : ℝ) + 1)⁻¹ < a (φ n) := by
    intro n
    cases n with
    | zero => exact near 0 0
    | succ i => exact near (i+1) (φ i + 1)
  have small : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
        (show Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop from tendsto_natCast_atTop_atTop)
    exact tendsto_inv_atTop_zero.comp ht
  refine ⟨φ, mono, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro t ht
    filter_upwards [small.eventually (gt_mem_nhds (sub_pos.mpr ht))] with n hn
    linarith [approx n]
  · intro t ht
    obtain ⟨u, hu, hut⟩ := exists_between ht
    filter_upwards [mono.tendsto_atTop.eventually (upper u hu)] with n hn
    exact lt_of_le_of_lt hn hut

theorem regular_charts_of_limsup {ι : Type} {r : ℕ} {m : ℕ → ℕ}
    {X : ∀ k, Resolution ι (m k)} {W : Type} [Field W] [Algebra ℂ W] {vol : ℝ}
    {B : ℕ → Type} [∀ k, AddCommGroup (B k)] [∀ k, Module ℂ (B k)]
    [∀ k, FiniteDimensional ℂ (B k)] (res : ∀ k, (X k).regular →ₗ[ℂ] B k)
    (localData : ∀ k, RestrictionCharts ℂ W (res k))
    (C : ℝ) (cost : ∀ᶠ k in atTop, (finrank ℂ (B k) : ℝ) ≤ C * (m k : ℝ)^r)
    (upper : ∀ t : ℝ, vol < t → ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X k).regular ≤ t)
    (lower : ∀ t : ℝ, t < vol → ∀ N : ℕ, ∃ k ≥ N,
      t < ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X k).regular) :
    RegularSectionCharts r m X W vol := by
  obtain ⟨φ, mono, top⟩ := volume_realizing_subsequence
    (fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X k).regular)
    vol upper lower
  exact .charts res localData C cost φ mono top

end Q473Plus.Cad


