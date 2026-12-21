import TowerVol24PeakBase
open Filter Topology
namespace Q473Plus.Cad

theorem volume_multiple_cofinal (q : ℕ) (hq : 0 < q) :
    Tendsto (fun k : ℕ => q * k) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  exact hk.trans (by simpa using Nat.mul_le_mul_right k (show 1 ≤ q from hq))

theorem volume_all_multiple_peak (q : ℕ) (hq : 0 < q) (f : ℕ → ℝ) :
    sInf {t : ℝ | ∀ᶠ j : ℕ in atTop, q ∣ j → f j ≤ t} =
    sInf {t : ℝ | ∀ᶠ k : ℕ in atTop, f (q * k) ≤ t} := by
  apply congrArg sInf
  ext t
  change (∀ᶠ j : ℕ in atTop, q ∣ j → f j ≤ t) ↔
    ∀ᶠ k : ℕ in atTop, f (q * k) ≤ t
  constructor
  · intro h
    exact ((volume_multiple_cofinal q hq).eventually h).mono fun k hk => hk ⟨k, rfl⟩
  · intro h
    obtain ⟨K, hK⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop (q * K)] with j hj
    rintro ⟨k, rfl⟩
    exact hK k (le_of_not_gt fun he => hj.not_gt (Nat.mul_lt_mul_of_pos_left he hq))
#print axioms volume_all_multiple_peak
end Q473Plus.Cad
