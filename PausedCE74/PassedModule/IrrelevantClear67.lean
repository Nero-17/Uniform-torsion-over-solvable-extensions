import MultSaturation
import Power27

open MvPolynomial
open Q473Plus.Effect.Payload.HilbertSingle

namespace Cartier473

variable {σ k : Type} [Fintype σ] [DecidableEq σ] [CommRing k]

private theorem variableStep67 (J : Ideal (MvPolynomial σ k))
    (a : MvPolynomial σ k) (N : ℕ)
    (h : ∀ i : σ, X i * a ∈ satStep J (Ideal.span (Set.range X)) N) :
    a ∈ satStep J (Ideal.span (Set.range X)) (N + 1) := by
  apply (satStep_succ _ _ _ _).mpr
  let K := satStep J (Ideal.span (Set.range X)) N
  have sub : Ideal.span (Set.range X) ≤ satStep K (Ideal.span {a}) 1 := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩ y hy
    rw [pow_one, Ideal.mem_span_singleton] at hy
    obtain ⟨b, rfl⟩ := hy
    convert K.mul_mem_left b (h i) using 1
    ring
  intro z hz
  rw [mul_comm]
  exact sub hz a (by
    rw [pow_one]
    exact Ideal.subset_span (Set.mem_singleton a))

theorem irrelevantClear67 (J : Ideal (MvPolynomial σ k))
    (a : MvPolynomial σ k) (n : σ → ℕ) (N : ℕ)
    (bound : (∑ i, n i) ≤ N)
    (clear : ∀ i, X i ^ n i * a ∈ J) :
    a ∈ satStep J (Ideal.span (Set.range X)) (N + 1) := by
  induction N using Nat.strong_induction_on generalizing a n with
  | ind N ih =>
    apply variableStep67
    intro i
    by_cases hi : n i = 0
    · have ha : a ∈ J := by simpa [hi] using clear i
      intro y _
      exact J.mul_mem_left y (J.mul_mem_left _ ha)
    let m : σ → ℕ := fun j => if j = i then n i - 1 else n j
    have lt : (∑ j, m j) < N := by
      refine lt_of_lt_of_le (Finset.sum_lt_sum ?_ ?_) bound
      · intro j _
        by_cases hj : j = i
        · subst j
          simp [m]
        · simp [m, hj]
      · exact ⟨i, Finset.mem_univ i, by simp [m] <;> omega⟩
    apply satStep_mono J (Ideal.span (Set.range X)) (Nat.succ_le_of_lt lt)
    refine ih _ lt (X i * a) m le_rfl ?_
    intro j
    by_cases hj : j = i
    · subst j
      have he : m i + 1 = n i := by simp [m] <;> omega
      rw [← mul_assoc, ← pow_succ, he]
      exact clear i
    · rw [show m j = n j by simp [m, hj], mul_left_comm]
      exact J.mul_mem_left _ (clear j)

theorem chartClear67 {B : σ → Type} [∀ i, CommRing (B i)]
    (q : ∀ i : σ, MvPolynomial {j : σ // j ≠ i} k →+* B i)
    (J : Ideal (MvPolynomial σ k)) (H : ∀ i, Ideal (B i))
    (clear : ∀ i (a : MvPolynomial σ k) (d : ℕ), a.IsHomogeneous d →
      q i (dehom11 k i a) ∈ H i → ∃ m : ℕ, X i ^ m * a ∈ J)
    (N : ℕ) (stop : satStep J (Ideal.span (Set.range X)) (N + 1) ≤
      satStep J (Ideal.span (Set.range X)) N)
    (a : MvPolynomial σ k) (d : ℕ) (ha : a.IsHomogeneous d)
    (localMem : ∀ i, q i (dehom11 k i a) ∈ H i) :
    a ∈ satStep J (Ideal.span (Set.range X)) N := by
  choose n hn using fun i => clear i a d ha (localMem i)
  apply (satStep_iff _ _ N stop a).mpr
  exact ⟨(∑ i, n i) + 1, irrelevantClear67 J a n _ le_rfl hn⟩

theorem chartKernel67 {B : σ → Type} [∀ i, CommRing (B i)]
    (q : ∀ i : σ, MvPolynomial {j : σ // j ≠ i} k →+* B i)
    (J : Ideal (MvPolynomial σ k))
    (clear : ∀ i (a : MvPolynomial σ k) (d : ℕ), a.IsHomogeneous d →
      dehom11 k i a ∈ RingHom.ker (q i) → ∃ m : ℕ, X i ^ m * a ∈ J)
    (N : ℕ) (stop : satStep J (Ideal.span (Set.range X)) (N + 1) ≤
      satStep J (Ideal.span (Set.range X)) N)
    (a : MvPolynomial σ k) (d : ℕ) (ha : a.IsHomogeneous d)
    (vanish : ∀ i, (q i).comp (dehom11 k i) a = 0) :
    a ∈ satStep J (Ideal.span (Set.range X)) N := by
  refine chartClear67 q J (fun _ => ⊥) ?_ N stop a d ha ?_
  · intro i f e hf h
    exact clear i f e hf (RingHom.mem_ker.mpr (Ideal.mem_bot.mp h))
  · intro i
    exact Ideal.mem_bot.mpr (vanish i)

end Cartier473


