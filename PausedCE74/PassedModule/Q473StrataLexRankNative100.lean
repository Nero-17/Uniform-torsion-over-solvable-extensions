import Q473StrataRecursiveRootNative100
import Q473StrataPathRankNative100
import Q473StrataRankPowerNative100
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem lexRankNative100 {d b d' b' m : ℕ} (hb : b' ≤ m)
    (drop : d' < d ∨ (d' = d ∧ b' < b)) :
    d' * (m+1) + b' < d * (m+1) + b := by
  rcases drop with h | ⟨rfl,h⟩
  · have hs := Nat.mul_le_mul_right (m+1) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hs
    omega
  · omega

theorem lexRootBoundNative100 (n M m : ℕ) (ds : List ℕ) (O : Type)
    (cert : recursiveRootNative100 n ds O) (d b : ℕ → ℕ)
    (hM : 1 ≤ M) (hd : ∀ k ∈ ds, k ≤ M)
    (hb : ∀ i < ds.length, b (i+1) ≤ m)
    (drop : ∀ i < ds.length, d (i+1) < d i ∨
      (d (i+1) = d i ∧ b (i+1) < b i)) :
    Finite O ∧ Nat.card O ≤ M ^ (d 0 * (m+1) + b 0) * n := by
  obtain ⟨hf,hc⟩ := recursiveRootBoundNative100 n ds O cert
  let rank := fun i => d i * (m+1) + b i
  have hr := pathRankBoundNative100 rank ds.length
    (fun i hi => lexRankNative100 (hb i hi) (drop i hi))
  exact ⟨hf,hc.trans (rankProdBoundNative100 ds M n rank hd hM hr)⟩
#print axioms lexRootBoundNative100
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
