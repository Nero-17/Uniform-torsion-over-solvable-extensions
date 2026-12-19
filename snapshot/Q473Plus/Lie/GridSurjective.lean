import Q473Plus.Lie.GridIntrinsic
import Q473.Limit.Rational
namespace Q473Plus.Lie.Grid.Model
open NormedSpace Topology Filter
set_option maxHeartbeats 1000000 in
theorem grid_surjective {p m : ℕ} [Fact p.Prime] {T : Type} [NormedRing T]
    [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    (ι : Mat m p →+* T) (cont : Continuous ι)
    (small : ∀ b : Mat m p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    (strict : ∀ (n : ℕ) (x y : Mat m p), (∃ a, x = (p : ℤ_[p])^2 • a) →
      (∃ b, y = (p : ℤ_[p])^2 • b) → (∃ z, x-y = (p : ℤ_[p])^n • z) →
      ∃ z : Mat m p, exp (ι x) - exp (ι y) - ι (x-y) = ι ((p : ℤ_[p])^(n+1) • z))
    (g : Mat m p) (level : ∃ a, g - 1 = (p : ℤ_[p])^2 • a) :
    ∃ x : Mat m p, (∃ a, x = (p : ℤ_[p])^2 • a) ∧ exp (ι x) = ι g := by
  let : CompactSpace (Mat m p) := inferInstanceAs (CompactSpace (Fin m → Fin m → ℤ_[p]))
  let F := fun b : Mat m p => exp (ι ((p : ℤ_[p])^2 • b))
  have cf : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro b
    have cc : Continuous (fun a : Mat m p => ι ((p : ℤ_[p])^2 • a)) := by fun_prop
    exact (analyticAt_exp_of_mem_ball _ (small b)).continuousAt.comp (f := fun a : Mat m p => ι ((p : ℤ_[p])^2 • a)) cc.continuousAt
  have approx (n : ℕ) : ∃ b z : Mat m p, F b - ι g = ι ((p : ℤ_[p])^(2+n) • z) := by
    induction n with
    | zero =>
      obtain ⟨a,ha⟩ := level
      refine ⟨0,-a,?_⟩
      simp only [F,smul_zero,map_zero,exp_zero,Nat.add_zero,smul_neg,← ha,map_neg,map_sub,map_one]
      abel
    | succ n ih =>
      obtain ⟨b,z,e⟩ := ih
      let c := b - (p : ℤ_[p])^n • z
      have diff : (p : ℤ_[p])^2 • c - (p : ℤ_[p])^2 • b = -((p : ℤ_[p])^(2+n) • z) := by
        rw [← smul_sub,show c-b = -((p : ℤ_[p])^n • z) by unfold c; abel,smul_neg,smul_smul,← pow_add]
      obtain ⟨w,hw⟩ := strict (2+n) _ _ ⟨c,rfl⟩ ⟨b,rfl⟩ ⟨-z,by rw [diff,smul_neg]⟩
      rw [diff,map_neg,← e] at hw
      refine ⟨c,w,?_⟩
      change F c - F b - -(F b - ι g) = _ at hw
      rw [← Nat.add_assoc,← hw]
      abel
  choose b z eq using approx
  have tp : Tendsto (fun n : ℕ => (p : ℚ_[p])^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  have lim : Tendsto (fun n => F (b n) - ι g) atTop (𝓝 0) := by
    intro U hU
    have ev := Q473.Limit.eventually_pow_smul_subset_of_isCompact (isCompact_range cont) tp U hU
    have tt : Tendsto (fun n : ℕ => 2+n) atTop atTop := by simpa [Nat.add_comm] using tendsto_add_atTop_nat 2
    change ∀ᶠ n in atTop, F (b n) - ι g ∈ U
    filter_upwards [tt.eventually ev] with n hn
    change F (b n) - ι g ∈ U
    rw [eq]
    apply hn
    refine ⟨ι (z n),⟨z n,rfl⟩,?_⟩
    dsimp only
    rw [← Nat.cast_pow,← Nat.cast_pow,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,map_nsmul]
  have hit : ι g ∈ Set.range F := by
    have lim2 : Tendsto (fun n => F (b n)) atTop (𝓝 (ι g)) := by simpa using lim.add_const (ι g)
    exact (isCompact_range cf).isClosed.mem_of_tendsto lim2 (Eventually.of_forall fun n => ⟨_,rfl⟩)
  obtain ⟨a,ha⟩ := hit
  exact ⟨_,⟨a,rfl⟩,ha⟩
end Q473Plus.Lie.Grid.Model
