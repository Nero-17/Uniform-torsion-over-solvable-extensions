import Q473Plus.Lie.PairDepth
import Q473Plus.Exact.ConjugateLog
namespace Q473Plus.Lie.Grid.Model
open Matrix NormedSpace Q473Plus.Exact
variable {p m : ℕ} [Fact p.Prime] {T : Type} [NormedRing T] [NormedAlgebra ℚ_[p] T]
    [CompleteSpace T] (U : Subgroup (Mat m p)ˣ) (X : U → Mat m p)
theorem logGrid_power (ι : Mat m p →+* T) (inj : Function.Injective ι)
    (small : ∀ b : Mat m p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    (deep : ∀ g, ∃ a, X g = (p : ℤ_[p])^2 • a)
    (expX : ∀ g, exp (ι (X g)) = ι g.val.val)
    (g : U) (c : ℕ) :
    X (g^(p^c)) = (p : ℤ_[p])^c • X g := by
  have sm (u : U) : ι (X u) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius := by
    obtain ⟨a,ha⟩ := deep u
    rw [ha]
    exact small _
  have sm' : ι ((p : ℤ_[p])^c • X g) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius := by
    obtain ⟨a,ha⟩ := deep g
    rw [ha,smul_comm]
    exact small _
  apply inj
  have e := log_intertwine (sm (g^(p^c))) sm' (a := 1) (by
    rw [one_mul,mul_one,expX,← Nat.cast_pow,Nat.cast_smul_eq_nsmul,map_nsmul,← Nat.cast_smul_eq_nsmul ℚ_[p],padicExpPower (sm g),expX,← map_pow]
    rfl
    )
  simpa using e
end Q473Plus.Lie.Grid.Model
