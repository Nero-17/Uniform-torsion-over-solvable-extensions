import Q473Plus.Effect.StdGotzmannValues
import Q473Plus.Effect.StdThetaCoeff
namespace Q473Plus.Effect.RankTables.StandardChart
open Polynomial Q473Plus.Effect.Atlas

def gotzmannD (m : ℕ) := recoverLength (4*m+1) 0 (thetaCoeff m)
def hilbertD (m t : ℕ) := (2*level m*t)^(4*m) - (2*level m*t-1)^(4*m)

theorem thetaPoly_degree (m : ℕ) : (thetaPoly m).natDegree ≤ 4*m := by
  let p : Polynomial ℚ := C ((2 * level m : ℕ) : ℚ) * X
  have hp : p.natDegree ≤ 1 := by
    simpa [p] using natDegree_C_mul_le ((2 * level m : ℕ) : ℚ) X
  have hq : (p-1).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le hp (by simp))
  exact (natDegree_sub_le _ _).trans (max_le
    (by rw [natDegree_pow]; simpa only [Nat.mul_one] using Nat.mul_le_mul_left (4*m) hp)
    (by rw [natDegree_pow]; simpa only [Nat.mul_one] using Nat.mul_le_mul_left (4*m) hq))

theorem gotzmannD_spec (m : ℕ) (l : List ℕ) (h : GotzmannExpansion (thetaPoly m) l) :
    gotzmannD m = l.length :=
  gotzmann_length _ _ _ (thetaPoly_degree m) (thetaCoeff_spec m) l h

theorem thetaPoly_eval (m t : ℕ) (ht : 0 < t) :
    (thetaPoly m).eval (t : ℚ) = (hilbertD m t : ℚ) := by
  have lev : 0 < level m := (Nat.zero_le _).trans_lt (level_large m)
  have h : 1 ≤ 2 * level m * t := Nat.succ_le_of_lt (by positivity)
  rw [hilbertD,Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le _ _) _),Nat.cast_pow,Nat.cast_pow,
    Nat.cast_sub h]
  simp [thetaPoly]
end Q473Plus.Effect.RankTables.StandardChart

