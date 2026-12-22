import Q473Plus.Effect.StandardChart
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query

def hilbertX (m t : ℕ) := (2 * level m * t) ^ (4*m)
def hilbertG (m t : ℕ) := 3^(4*m) * (2 * level m * t) ^ (8*m)
def codimX (m : ℕ) := embeddingRank m - (4*m+1)
def codimG (m : ℕ) := graphWidth m - (8*m+1)

theorem embedding_ge (m : ℕ) : 4^(4*m) ≤ embeddingRank m := by
  by_cases h : m = 0
  · simp [h,embeddingRank]
  exact Nat.pow_le_pow_left (by have := level_large m; omega) _

theorem graph_ge (m : ℕ) : 4^(8*m) ≤ graphWidth m := by
  rw [show 8*m = 4*m + 4*m by ring,pow_add]
  exact (Nat.mul_le_mul (embedding_ge m) (embedding_ge m)).trans
    (Nat.le_mul_of_pos_left _ ((show 0 < 4^(4*m) by positivity).trans_le (embedding_ge m)))

theorem width_bound (a : ℕ) : a+1 ≤ 4^a := by
  exact (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 4) a))

theorem codimX_lt (m : ℕ) : codimX m < embeddingRank m := by
  unfold codimX
  have := (width_bound _).trans (embedding_ge m)
  omega

theorem codimG_lt (m : ℕ) : codimG m < graphWidth m := by
  unfold codimG
  have := (width_bound _).trans (graph_ge m)
  omega

theorem codimX_eq (m : ℕ) : embeddingRank m - codimX m = 4*m+1 :=
  Nat.sub_sub_self ((width_bound _).trans (embedding_ge m))

theorem codimG_eq (m : ℕ) : graphWidth m - codimG m = 8*m+1 :=
  Nat.sub_sub_self ((width_bound _).trans (graph_ge m))

theorem hilbertG_one (m : ℕ) : hilbertG m 1 ≤ graphWidth m := by
  unfold hilbertG graphWidth embeddingRank
  rw [mul_one,show 8*m = 4*m + 4*m by ring,pow_add]
  exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (by decide : 3 ≤ 4) _).trans (embedding_ge m))

theorem hilbertG_det (m t : ℕ) :
    hilbertG m t = (Matrix.det !![2*(2*(level m : ℤ)*t),2*(level m : ℤ)*t;2*(level m : ℤ)*t,2*(2*(level m : ℤ)*t)] : ℤ)^(4*m) := by
  rw [Matrix.det_fin_two_of]
  unfold hilbertG
  push_cast
  rw [show 8*m = 2*(4*m) by ring,pow_mul _ 2 (4*m),← mul_pow]
  congr 1
  ring
end Q473Plus.Effect.RankTables.StandardChart


