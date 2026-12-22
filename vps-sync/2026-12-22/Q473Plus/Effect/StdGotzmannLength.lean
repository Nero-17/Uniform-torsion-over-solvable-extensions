import Q473Plus.Effect.StdGotzmannBlocks
import Q473Plus.Effect.StdBinCoeff
namespace Q473Plus.Effect.RankTables.StandardChart
open Polynomial

def chunkCoeff (b j : ℕ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | c+1, n => binCoeff b j n + chunkCoeff (b+1) j c n

theorem chunkCoeff_spec (b j c n : ℕ) :
    chunkCoeff b j c n = (binChunk b j c).coeff n := by
  induction c generalizing b with
  | zero => simp [chunkCoeff,binChunk]
  | succ c ih => rw [chunkCoeff,binCoeff_spec,ih,binChunk,coeff_add]

def blockCount (f : ℕ → ℚ) (j : ℕ) := ((f j * j.factorial).num).toNat

def recoverLength : ℕ → ℕ → (ℕ → ℚ) → ℕ
  | 0, _, _ => 0
  | j+1, b, f =>
    let c := blockCount f j
    c + recoverLength j (b+c) (fun n => f n - chunkCoeff b j c n)

theorem recoverLength_spec (j b : ℕ) (f : ℕ → ℚ) (l : List ℕ)
    (sort : l.Pairwise (· ≥ ·)) (hi : ∀ i ∈ l, i < j)
    (rep : ∀ n, f n = (binSum b l).coeff n) : recoverLength j b f = l.length := by
  induction j generalizing b f l with
  | zero =>
    cases l with
    | nil => rfl
    | cons k s => exact (Nat.not_lt_zero _ (hi k (by simp))).elim
  | succ j ih =>
    obtain ⟨c,s,hs,lo,len,eq⟩ := binSplit b j l sort (fun i h => Nat.lt_succ_iff.mp (hi i h))
    have cnt : blockCount f j = c := by
      have pos : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
      rw [blockCount,rep,eq,coeff_add,binChunk_top,binSum_low _ _ _ lo,
        add_zero,mul_assoc,inv_mul_cancel₀ pos,mul_one]
      simp
    rw [recoverLength,cnt,len]
    apply congrArg (c + ·)
    apply ih _ _ _ hs lo
    intro n
    rw [rep,eq,coeff_add,chunkCoeff_spec,add_sub_cancel_left]

def GotzmannExpansion (P : Polynomial ℚ) (l : List ℕ) : Prop :=
  l.Pairwise (· ≥ ·) ∧ P = binSum 0 l

theorem gotzmann_length (P : Polynomial ℚ) (a : ℕ) (f : ℕ → ℚ)
    (degree : P.natDegree ≤ a) (coeff : ∀ n, f n = P.coeff n)
    (l : List ℕ) (h : GotzmannExpansion P l) :
    recoverLength (a+1) 0 f = l.length := by
  rw [h.2] at degree coeff
  exact recoverLength_spec _ _ _ l h.1 (fun i hi =>
    Nat.lt_succ_iff.mpr (binSum_bound _ _ _ h.1 degree i hi)) coeff
end Q473Plus.Effect.RankTables.StandardChart

