import ExpLift73
import ExpPower68

namespace Q473Plus.Lie.Grid.Model
open NormedSpace Q473Plus.Lie.Nearby
open scoped Matrix.Norms.Operator
variable {p d : ℕ} [Fact p.Prime]

theorem exp_power_lift_native06 (X : Matrix (Fin d) (Fin d) ℤ_[p])
    {U : Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ} (g : U) (r : ℕ)
    (h2 : exp (qpMatrix66 p d ((p : ℤ_[p])^2 • X)) =
      qpMatrix66 p d (g ^ (p ^ (2+r))).val.val) (n : ℕ) (hn : 2 ≤ n) :
    ∃ y, (g ^ (p ^ (n+r))).val.val - 1 =
      (p : ℤ_[p])^n • (X + (p : ℤ_[p])^(n-1) • y) := by
  letI : CompactSpace (Matrix (Fin d) (Fin d) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin d → Fin d → ℤ_[p]))
  have completeMatrix : CompleteSpace (Matrix (Fin d) (Fin d) ℚ_[p]) :=
    FiniteDimensional.completeSpace ℚ_[p] _
  apply exp_unit_lift73 n hn X (g ^ (p ^ (n+r))).val
  have h := @Q473Plus.Lie.exp_shift_power68 p ‹Fact p.Prime›
    (Matrix (Fin d) (Fin d) ℤ_[p]) (Matrix (Fin d) (Fin d) ℚ_[p])
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance completeMatrix
    (qpMatrix66 p d) (qpMatrix66_continuous p d) X U g r h2 (n-2)
  rw [Nat.sub_add_cancel hn] at h
  exact h

end Q473Plus.Lie.Grid.Model
