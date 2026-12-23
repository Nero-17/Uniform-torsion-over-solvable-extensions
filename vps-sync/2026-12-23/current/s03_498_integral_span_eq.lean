import s03_488
import s03_498a_padic_off_witness
import s03_498_padic_diag_span

namespace Q473.Integral498
open PadicDiag498 Q473Plus.Surface498a

variable {p n t : ℕ} [Fact p.Prime]

private lemma anti {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ‖x‖ ≤ ‖y‖) : y.valuation ≤ x.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hy,
    zpow_le_zpow_iff_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt :
      (1 : ℝ) < p), neg_le_neg_iff] at h
  exact h

private noncomputable def ord (p : ℕ) [Fact p.Prime] : Weight488.Ord ℚ_[p] where
  v := fun x => x.valuation
  mul _ _ hx hy := Padic.valuation_mul hx hy
  add _ _ _ _ h := Padic.le_valuation_add h
  neg x := by
    by_cases h : x = 0
    · simp [h]
    exact le_antisymm (anti h (neg_ne_zero.mpr h) (by simp))
      (anti (neg_ne_zero.mpr h) h (by simp))

private lemma criterion (A : Mat n p) :
    good t A ↔ A.trace = 0 ∧ Weight488.P (ord p) (t : ℤ) A := by
  unfold good Weight488.P Weight488.Bound
  simp only [ord]
  constructor
  · rintro ⟨h,w⟩
    refine ⟨h, fun i j => ?_⟩
    by_cases e : A i j = 0
    · exact Or.inl e
    exact Or.inr (by linarith [w i j e])
  · rintro ⟨h,w⟩
    exact ⟨h, fun i j e => by linarith [(w i j).resolve_left e]⟩

lemma integral_smul (c : ℤ_[p]) {A : Mat n p} (h : good t A) :
    good t (c • A) := by
  refine ⟨by rw [Matrix.trace_smul, h.1, smul_zero], ?_⟩
  intro i j hz
  change (c : ℚ_[p]) * A i j ≠ 0 at hz
  change (t : ℤ) ≤ (n : ℤ) * ((c : ℚ_[p]) * A i j).valuation + j.val - i.val
  have a : A i j ≠ 0 := fun e => hz (by rw [e, mul_zero])
  have b := anti hz a (by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) c.property)
  linarith [h.2 i j a, mul_le_mul_of_nonneg_left b (Int.natCast_nonneg n)]

lemma decomposition (A : Mat n p) :
    A = Matrix.diagonal (fun i => A i i) +
      ∑ i, ∑ j, entry i j (if i = j then 0 else A i j) := by
  ext r c
  rw [Matrix.add_apply, Matrix.sum_apply]
  rw [Finset.sum_eq_single r]
  · rw [Matrix.sum_apply, Finset.sum_eq_single c]
    · by_cases h : r = c
      · subst c
        simp [entry]
      · simp [entry, h]
    · intro j _ hj
      simp [entry, Ne.symm hj]
    · simp
  · intro i _ hi
    simp [Matrix.sum_apply, entry, Ne.symm hi]
  · simp

theorem span_eq (hn : 3 ≤ n) (ht : 0 < t) (cop : t.Coprime n) (A : Mat n p) :
    A ∈ Submodule.span ℤ_[p]
      {Z : Mat n p | ∃ X Y : Mat n p, good t X ∧ good t Y ∧ X * Y - Y * X = Z} ↔
      good (2*t) A := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem Z hz =>
      obtain ⟨X,Y,hx,hy,rfl⟩ := hz
      obtain ⟨w,tr⟩ := Weight488.bracket (ord p) ((criterion X).mp hx).2
        ((criterion Y).mp hy).2
      apply (criterion _).mpr
      exact ⟨tr, by simpa only [two_mul, Nat.cast_add] using w⟩
    | zero => exact ⟨by simp, fun i j h => False.elim (h rfl)⟩
    | add X Y _ _ hx hy =>
      apply (criterion _).mpr
      refine ⟨by rw [Matrix.trace_add, hx.1, hy.1, add_zero], fun i j => ?_⟩
      exact Weight488.add_bound (ord p) (((criterion X).mp hx).2 i j)
        (((criterion Y).mp hy).2 i j)
    | smul c X _ hx => exact integral_smul c hx
  · intro h
    have wt (i j : Fin n) (e : A i j ≠ 0) :
        2 * (t : ℤ) ≤ (n : ℤ) * (A i j).valuation + j.val - i.val := by
      simpa using h.2 i j e
    rw [decomposition A]
    apply Submodule.add_mem _ (diag_span hn ht cop A h.1 wt)
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    by_cases hij : i = j
    · simp [hij, show entry j j (0 : ℚ_[p]) = 0 by ext; simp [entry]]
    simp only [hij, ↓reduceIte]
    apply Submodule.subset_span
    exact Off498.witness hn ht cop i j hij (A i j) (or_iff_not_imp_left.mpr (wt i j))

end Q473.Integral498
#print axioms Q473.Integral498.span_eq
