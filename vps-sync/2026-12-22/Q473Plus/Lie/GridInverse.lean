import Q473Plus.Lie.PairDepth
import Q473Plus.Exact.ConjugateLog
namespace Q473Plus.Lie.Grid.Model
open Matrix NormedSpace Q473Plus.Exact
variable {p m : ℕ} [Fact p.Prime] {T : Type} [NormedRing T] [NormedAlgebra ℚ_[p] T]
    [CompleteSpace T] (U : Subgroup (Mat m p)ˣ) (X : U → Mat m p)
theorem logGrid_inverse (ι : Mat m p →+* T) (inj : Function.Injective ι)
    (small : ∀ b : Mat m p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    (deep : ∀ g, ∃ a, X g = (p : ℤ_[p])^2 • a)
    (expX : ∀ g, exp (ι (X g)) = ι g.val.val)
    : X 1 = 0 ∧ ∀ g, X g⁻¹ = -X g := by
  have sm (u : U) : ι (X u) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius := by
    obtain ⟨a,ha⟩ := deep u
    rw [ha]
    exact small _
  constructor
  · apply inj
    rw [map_zero]
    have hz := small 0
    rw [smul_zero,map_zero] at hz
    have e := log_intertwine (sm 1) hz (a := 1) (by simp [expX])
    simpa using e
  · intro g
    apply inj
    rw [map_neg]
    have hn : -ι (X g) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius := by
      simpa only [Metric.mem_eball,edist_dist,dist_zero_right,norm_neg] using sm g
    have hneg : exp (-ι (X g)) = exp (ι (X g⁻¹)) := by
      calc
        _ = (exp (ι (X g⁻¹)) * exp (ι (X g))) * exp (-ι (X g)) := by
          rw [expX,expX,← map_mul]
          simp
        _ = _ := by
          rw [mul_assoc,← exp_add_of_commute_of_mem_ball (Commute.refl _).neg_right (sm g) hn,
            add_neg_cancel,exp_zero,mul_one]
    have e := log_intertwine (sm g⁻¹) hn (a := 1) (by rw [one_mul,mul_one,hneg])
    simpa using e
end Q473Plus.Lie.Grid.Model
