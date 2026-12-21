import Q473StrataRecursiveRootNative100
import Q473StrataProdPowerNative100
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem heightBudgetNative104
    (n : ℕ) (ds : List ℕ) (O : Type)
    (M rank extra : ℕ) (c : ℕ → ℕ)
    (cert : recursiveRootNative100 n ds O)
    (hM : 1 ≤ M) (hd : ∀ d ∈ ds, d ≤ M)
    (hc : c ds.length ≤ rank)
    (hlen : ds.length ≤ c ds.length + extra) :
    Finite O ∧ Nat.card O ≤ M ^ (rank + extra) * n := by
  obtain ⟨hf, hcard⟩ := recursiveRootBoundNative100 n ds O cert
  have hdepth : ds.length ≤ rank + extra := by omega
  refine ⟨hf, hcard.trans ?_⟩
  exact Nat.mul_le_mul_right n
    ((prodBoundNative100 ds M hd).trans (Nat.pow_le_pow_right hM hdepth))
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
