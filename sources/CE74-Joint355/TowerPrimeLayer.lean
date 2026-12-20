import TowerPrime7
import TowerTorsion9
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank

theorem towerPrimeLayer {g d D : ℕ} {C : ℕ → ℕ → ℕ}
    (i : Member g d) {A : Type*} [AddCommGroup A]
    (f : A →+ i.variety.fieldPoints (solvableClosure i.K)) (inj : Function.Injective f)
    (outside : ∀ p : ℕ, p.Prime → p ∉ towerPrimeSet C D g d →
      ∀ x : i.variety.fieldPoints (solvableClosure i.K), p • x = 0 → x = 0)
    (e : ℕ → ℕ) (tors : ∀ x : A, 0 < addOrderOf x)
    (depth : ∀ p ∈ towerPrimeSet C D g d, Nat.Prime p → ∀ k : ℕ, ∀ y : A, addOrderOf y = p^k → k ≤ e p)
    (kernel : ∀ n : ℕ, 0 < n → (∀ x : A, n • x = 0) → Finite A ∧ Nat.card A ≤ n^(2*g)) :
    Finite A ∧ Nat.card A ≤ ∏ p ∈ towerPrimeSet C D g d, p^(2*g*e p) := by
  refine Q473Plus.TowerTorsion9.count _ e g tors ?_ depth kernel (fun p hp => (towerPrimeSet_spec.mp hp).1)
  intro p hp y hy
  by_contra hn
  have hz : y = 0 := by
    apply inj
    rw [map_zero]
    apply outside p hp hn
    rw [← map_nsmul, ← hy, addOrderOf_nsmul_eq_zero, map_zero]
  exact hp.ne_one (by simpa [hz] using hy.symm)
end Q473Plus.Effect.RankTables
