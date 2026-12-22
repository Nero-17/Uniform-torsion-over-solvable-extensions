import Q473Plus.Effect.StdGotzmannLength
import Q473Plus.Effect.StdHilbertValues
namespace Q473Plus.Effect.RankTables.StandardChart
open Polynomial Q473Plus.Effect.Atlas

noncomputable def hilbertPolyX (m : ℕ) : Polynomial ℚ :=
  C (embeddingRank m : ℚ) * X^(4*m)
noncomputable def hilbertPolyG (m : ℕ) : Polynomial ℚ :=
  C (hilbertG m 1 : ℚ) * X^(8*m)

def gotzmannX (m : ℕ) :=
  recoverLength (4*m+1) 0 (fun n => if n = 4*m then (embeddingRank m : ℚ) else 0)
def gotzmannG (m : ℕ) :=
  recoverLength (8*m+1) 0 (fun n => if n = 8*m then (hilbertG m 1 : ℚ) else 0)

theorem gotzmannX_spec (m : ℕ) (l : List ℕ) (h : GotzmannExpansion (hilbertPolyX m) l) :
    gotzmannX m = l.length := by
  apply gotzmann_length _ _ _ _ _ l h
  · simpa [hilbertPolyX] using natDegree_C_mul_le (embeddingRank m : ℚ) (X^(4*m))
  · intro n
    simp [hilbertPolyX,coeff_X_pow,eq_comm]

theorem gotzmannG_spec (m : ℕ) (l : List ℕ) (h : GotzmannExpansion (hilbertPolyG m) l) :
    gotzmannG m = l.length := by
  apply gotzmann_length _ _ _ _ _ l h
  · simpa [hilbertPolyG] using natDegree_C_mul_le (hilbertG m 1 : ℚ) (X^(8*m))
  · intro n
    simp [hilbertPolyG,coeff_X_pow,eq_comm]

theorem hilbertPolyX_eval (m t : ℕ) : (hilbertPolyX m).eval (t : ℚ) = (hilbertX m t : ℚ) := by
  simp [hilbertPolyX,embeddingRank,hilbertX,mul_pow]

theorem hilbertPolyG_eval (m t : ℕ) : (hilbertPolyG m).eval (t : ℚ) = (hilbertG m t : ℚ) := by
  simp [hilbertPolyG,hilbertG,mul_pow,mul_assoc]
end Q473Plus.Effect.RankTables.StandardChart


