import Mathlib

namespace Q473.PrimeScan

def good (p : ℕ) : Prop := p.Prime ∧ p % 4 = 1

instance : DecidablePred good := fun p => by
  unfold good
  infer_instance

def scan (B : ℕ) : List ℕ :=
  (List.range B).filter (fun p => decide (good p))

theorem scan_length (B : ℕ) : (scan B).length = Nat.count good B := by
  rw [Nat.count, List.countP_eq_length_filter]
  rfl

theorem scan_eq (B : ℕ) :
    scan B = (List.range (Nat.count good B)).map (Nat.nth good) := by
  induction B with
  | zero => simp [scan]
  | succ B ih =>
    have step : scan (B + 1) = scan B ++ (if good B then [B] else []) := by
      by_cases h : good B <;> simp [scan, List.range_succ, h]
    rw [step, ih, Nat.count_succ]
    by_cases h : good B
    · simp only [if_pos h, List.range_succ, List.map_append, List.map_cons,
        List.map_nil, Nat.nth_count h]
    · simp [h]

theorem scan_get (B i : ℕ) (hi : i < (scan B).length) :
    (scan B)[i] = Nat.nth good i := by
  simp [scan_eq]

theorem valid_index_iff (B i : ℕ) :
    i < (scan B).length ↔ Nat.nth good i < B := by
  have hinf : (Set.ofPred good).Infinite :=
    Nat.infinite_setOfPred_prime_modEq_one (k := 4) (by decide)
  rw [scan_length]
  exact Nat.lt_nth_iff_count_lt hinf

end Q473.PrimeScan
