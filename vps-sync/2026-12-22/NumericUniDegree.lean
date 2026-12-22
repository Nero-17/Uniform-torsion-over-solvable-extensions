import NumericUni

namespace Q473Plus.Effect.Payload
open Polynomial
variable {K : Type*} [Field K] (c : ℕ → K) (k : ℕ)

def numericUniBound : ℕ :=
  (numericUniCode c k).foldr (fun t b => max t.1 b) 0

theorem numericUni_degree : (numericUni c k).natDegree ≤ numericUniBound c k := by
  unfold numericUni numericUniBound
  induction numericUniCode c k with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, List.foldr_cons]
    exact natDegree_add_le _ _ |>.trans (max_le_max (natDegree_monomial_le _) ih)

def numericUniValue (n : ℕ) : K :=
  ((numericUniCode c k).map (fun t => t.2 * (n : K) ^ t.1)).sum

theorem numericUni_eval (n : ℕ) : (numericUni c k).eval (n : K) = numericUniValue c k n := by
  unfold numericUni numericUniValue
  induction numericUniCode c k with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, eval_add, eval_monomial, ih,
      List.map_cons, List.sum_cons]

def numericUniTest [DecidableEq K] (n : ℕ) : Bool :=
  decide (numericUniValue c k n ≠ 0)

theorem numericUni_nonzero [DecidableEq K] {n : ℕ}
    (h : numericUniTest c k n = true) : numericUni c k ≠ 0 := by
  intro hz
  simpa [numericUniTest, ← numericUni_eval, hz] using h

theorem numericUni_witness [CharZero K] [DecidableEq K] (h : numericUni c k ≠ 0) :
    ∃ n, numericUniTest c k n = true := by
  classical
  by_contra hn
  have sub : Set.range (fun n : ℕ => (n : K)) ⊆
      (↑(numericUni c k).roots.toFinset : Set K) := by
    rintro _ ⟨n, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots h, IsRoot, numericUni_eval]
    by_contra ne
    exact hn ⟨n, by simp [numericUniTest, ne]⟩
  exact (Set.infinite_range_of_injective (Nat.cast_injective (R := K)))
    ((Finset.finite_toSet _).subset sub)

end Q473Plus.Effect.Payload
