import Mathlib

namespace Q473Plus.Lie.Greenberg

variable {R ι : Type} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι]

theorem newton_step (p : R) (M : Matrix ι ι R)
    (k n : ℕ) (h : 2 * n ≤ k) (d : R) (hd : M.det * d = p ^ n)
    (r : ι → R) (deep : ∀ i, p ^ k ∣ r i) :
    ∃ v : ι → R, (∀ i, p ^ (k - n) ∣ v i) ∧ M.mulVec v = -r := by
  choose w hw using deep
  refine ⟨M.adjugate.mulVec (fun i => p ^ (k - n) * (-(d * w i))), ?_, ?_⟩
  · intro i
    change p ^ (k - n) ∣
      ∑ j, M.adjugate i j * (p ^ (k - n) * (-(d * w j)))
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    rw [hw i]
    calc
      M.det * (p ^ (k - n) * (-(d * w i))) =
          -((M.det * d) * p ^ (k - n) * w i) := by ring
      _ = -(p ^ k * w i) := by
        rw [hd, ← pow_add, Nat.add_sub_of_le (by omega : n ≤ k)]

theorem newton_increase (p : R) (M : Matrix ι ι R)
    (k n : ℕ) (h : 2 * n ≤ k) (d : R) (hd : M.det * d = p ^ n)
    (F : (ι → R) → ι → R) (x : ι → R)
    (deep : ∀ i, p ^ k ∣ F x i)
    (error : ∀ v : ι → R, (∀ i, p ^ (k - n) ∣ v i) →
      ∀ i, p ^ (2 * (k - n)) ∣ F (x + v) i - F x i - M.mulVec v i) :
    ∃ v : ι → R, (∀ i, p ^ (k - n) ∣ v i) ∧
      M.mulVec v = -F x ∧ ∀ i, p ^ (2 * (k - n)) ∣ F (x + v) i := by
  obtain ⟨v, hv, hMv⟩ := newton_step p M k n h d hd (F x) deep
  refine ⟨v, hv, hMv, ?_⟩
  intro i
  have hi := error v hv i
  rw [hMv, Pi.neg_apply, sub_neg_eq_add, sub_add_cancel] at hi
  exact hi

end Q473Plus.Lie.Greenberg
