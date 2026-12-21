import L10
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Finset.Max

namespace Q473Plus.Audit
open Matrix

private theorem m10_sum_lt {K ι : Type*} [NormedField K]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (s : Finset ι) (f : ι → K) {c : ℝ} (hc : 0 < c)
    (h : ∀ i, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (ultra _ _) (max_lt (h a) ih)

/-- B and C encode T inside V and multiplication by δ from V to T.
The largest absolute value is a least-valuation entry. -/
theorem m10_least_entry {K ι : Type*} [NormedField K] [Fintype ι] [DecidableEq ι]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (δ : K) (hd : δ ≠ 0) (B C X Y : Matrix ι ι K)
    (hb : ∀ i j, ‖B i j‖ ≤ 1) (hc : ∀ i j, ‖C i j‖ ≤ 1)
    (cb : C * B = δ • (1 : Matrix ι ι K)) (eq : X * B = B * Y)
    (i j : ι) (unit : ‖Y i j‖ = 1) :
    ∃ a b, X a b ≠ 0 ∧ ‖δ‖ ≤ ‖X a b‖ ∧ ∀ u v, ‖X u v‖ ≤ ‖X a b‖ := by
  classical
  have hδ := norm_pos_iff.mpr hd
  have idn : C * (X * B) = δ • Y := by
    rw [eq, ← Matrix.mul_assoc, cb, smul_mul_assoc, Matrix.one_mul]
  obtain ⟨z, _, hz⟩ := Finset.exists_max_image (Finset.univ : Finset (ι × ι))
    (fun t => ‖X t.1 t.2‖) ⟨(i,j), Finset.mem_univ _⟩
  have high (u v : ι) : ‖X u v‖ ≤ ‖X z.1 z.2‖ := hz (u,v) (Finset.mem_univ _)
  have lower : ‖δ‖ ≤ ‖X z.1 z.2‖ := by
    by_contra! low
    have small (u : ι) : ‖(X * B) u j‖ < ‖δ‖ := by
      rw [Matrix.mul_apply]
      apply m10_sum_lt ultra _ _ hδ
      intro v
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hb v j))
        ((high u v).trans_lt low)
    have bad : ‖(C * (X * B)) i j‖ < ‖δ‖ := by
      rw [Matrix.mul_apply]
      apply m10_sum_lt ultra _ _ hδ
      intro u
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hc i u)) (small u)
    rw [idn, Matrix.smul_apply, smul_eq_mul, norm_mul, unit, mul_one] at bad
    exact (lt_irrefl _) bad
  exact ⟨z.1, z.2, norm_pos_iff.mp (hδ.trans_le lower), lower, high⟩

end Q473Plus.Audit

namespace Q473Plus.Audit

theorem m10_discriminant_entry {K ι κ : Type*} [NormedField K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (D G : Matrix κ κ K) (hg : ‖G.det‖ ≤ 1)
    {c : ℝ} (pos : 0 < c) (disc : c ≤ ‖(D.transpose * G * D).det‖)
    (B C X Y : Matrix ι ι K)
    (hb : ∀ i j, ‖B i j‖ ≤ 1) (hc : ∀ i j, ‖C i j‖ ≤ 1)
    (cb : C * B = D.det • (1 : Matrix ι ι K)) (eq : X * B = B * Y)
    (i j : ι) (unit : ‖Y i j‖ = 1) :
    ∃ a b, X a b ≠ 0 ∧ c ≤ ‖D.det‖ ^ 2 ∧ ‖D.det‖ ≤ ‖X a b‖ ∧
      c ≤ ‖X a b‖ ^ 2 ∧ ∀ u v, ‖X u v‖ ≤ ‖X a b‖ := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, norm_mul, norm_mul] at disc
  have bound : c ≤ ‖D.det‖ ^ 2 := by
    rw [pow_two]
    exact disc.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) hg) (norm_nonneg _))
  have hd : D.det ≠ 0 := by
    intro h
    rw [h, norm_zero, pow_two, zero_mul] at bound
    exact (not_le_of_gt pos) bound
  obtain ⟨a, b, hn, hl, hm⟩ :=
    m10_least_entry ultra D.det hd B C X Y hb hc cb eq i j unit
  refine ⟨a, b, hn, bound, hl, bound.trans ?_, hm⟩
  rw [pow_two, pow_two]
  exact mul_le_mul hl hl (norm_nonneg _) (norm_nonneg _)

end Q473Plus.Audit
