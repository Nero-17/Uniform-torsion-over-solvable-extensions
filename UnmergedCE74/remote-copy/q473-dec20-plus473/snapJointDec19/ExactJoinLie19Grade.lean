import Q473Plus.Exact.FreeDynkin

namespace Q473Plus.Exact
open PowerSeries

inductive WordDegree (K : Type) [Field K] : ℕ → FreeAlgebra K Bool → Prop
  | zero (n : ℕ) : WordDegree K n 0
  | scalar (a : K) : WordDegree K 0 (algebraMap K (FreeAlgebra K Bool) a)
  | letter (i : Bool) : WordDegree K 1 (FreeAlgebra.ι K i)
  | add {n : ℕ} {a b : FreeAlgebra K Bool} :
      WordDegree K n a → WordDegree K n b → WordDegree K n (a + b)
  | smul {n : ℕ} (c : K) {a : FreeAlgebra K Bool} :
      WordDegree K n a → WordDegree K n (c • a)
  | mul {m n : ℕ} {a b : FreeAlgebra K Bool} :
      WordDegree K m a → WordDegree K n b → WordDegree K (m + n) (a * b)

variable {K : Type} [Field K]

theorem WordDegree.sum {ι : Type} (s : Finset ι)
    (f : ι → FreeAlgebra K Bool) (n : ℕ)
    (h : ∀ i ∈ s, WordDegree K n (f i)) :
    WordDegree K n (∑ i ∈ s, f i) := by
  exact Finset.sum_induction f (WordDegree K n)
    (fun _ _ ha hb => WordDegree.add ha hb) (WordDegree.zero n) h

theorem WordDegree.sub {n : ℕ} {x y : FreeAlgebra K Bool}
    (hx : WordDegree K n x) (hy : WordDegree K n y) : WordDegree K n (x-y) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hx.add (hy.smul (-1))

def WordHomogeneous (F : PowerSeries (FreeAlgebra K Bool)) : Prop :=
  ∀ n : ℕ, WordDegree K n (coeff n F)

theorem WordHomogeneous.mul {F G : PowerSeries (FreeAlgebra K Bool)}
    (hF : WordHomogeneous F) (hG : WordHomogeneous G) :
    WordHomogeneous (F * G) := by
  intro n
  rw [coeff_mul]
  apply WordDegree.sum
  intro ij hij
  have he : ij.1 + ij.2 = n := by simpa using hij
  simpa only [he] using WordDegree.mul (hF ij.1) (hG ij.2)

theorem graded_power_coeff (f : PowerSeries (FreeAlgebra K Bool)) (hf : coeff 0 f = 0)
    (N : ℕ) (ih : ∀ m < N, WordDegree K m (coeff m f)) :
    ∀ k : ℕ, 2 ≤ k → WordDegree K N (coeff N (f ^ k)) := by
  have hzero (k : ℕ) : coeff 0 (f ^ (k + 1)) = 0 := by
    rw [pow_succ, coeff_mul]
    simp [hf]
  have hpow : ∀ k : ℕ, ∀ m ≤ N, m < N ∨ 1 ≤ k →
      WordDegree K m (coeff m (f ^ (k + 1))) := by
    intro k
    induction k with
    | zero =>
        intro m _ h
        rw [pow_one]
        exact ih m (by omega)
    | succ k hk =>
        intro m hmN _
        rw [pow_succ, coeff_mul]
        apply WordDegree.sum
        intro t ht
        obtain ⟨i,j⟩ := t
        have hij : i+j = m := by simpa using ht
        change WordDegree K m (coeff i (f ^ (k+1)) * coeff j f)
        by_cases hi : i = 0
        · subst i
          rw [hzero, zero_mul]
          exact .zero m
        by_cases hj : j = 0
        · subst j
          rw [hf, mul_zero]
          exact .zero m
        rw [← hij]
        exact .mul (hk i (by omega) (Or.inl (by omega))) (ih j (by omega))
  intro k hk
  cases k with
  | zero => omega
  | succ k => exact hpow k N le_rfl (Or.inr (by omega))

theorem logPart_split_one (p : ℕ) [Fact p.Prime]
    {A : Type} [Ring A] [Algebra ℚ_[p] A]
    (f : PowerSeries A) (n : ℕ) (hn : 0 < n) :
    logPart p f n = coeff n (f - 1) +
      ∑ k ∈ Finset.Icc 2 n,
        ((-1 : ℚ_[p]) ^ (k + 1) / k) • coeff n ((f - 1) ^ k) := by
  have hi : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : 1 ∉ Finset.Icc 2 n := by simp
  unfold logPart
  rw [hi, Finset.sum_insert hnot]
  norm_num

end Q473Plus.Exact
