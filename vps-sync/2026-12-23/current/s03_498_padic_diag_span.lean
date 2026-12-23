import s03_498_cycle_span
import s03_498_diag_bracket

namespace Q473.PadicDiag498
open Q473.CE74.Diagonal498 Q473.Cycle498

variable {p n : ℕ} [Fact p.Prime]

abbrev Mat (n p : ℕ) [Fact p.Prime] := Matrix (Fin n) (Fin n) ℚ_[p]

def good (t : ℕ) (X : Mat n p) : Prop :=
  X.trace = 0 ∧ ∀ i j, X i j ≠ 0 →
    (t : ℤ) ≤ (n : ℤ) * (X i j).valuation + j.val - i.val

lemma single_good (t x : ℕ) (i j : Fin n) (hne : i ≠ j)
    (hw : (t : ℤ) ≤ (n : ℤ) * x + j.val - i.val) :
    good t ((p : ℚ_[p]) ^ x • E i j : Mat n p) := by
  refine ⟨unit_trace i j hne _, ?_⟩
  intro a b hab
  have ha : a = i := by
    by_contra h
    simp [E, h] at hab
  have hb : b = j := by
    by_contra h
    simp [E, h] at hab
  subst a
  subst b
  have val : ((p : ℚ_[p]) ^ x).valuation = x := by
    rw [← zpow_natCast, Padic.valuation_zpow, Padic.valuation_p, mul_one]
  simpa [E, val] using hw

theorem diag_span {t : ℕ} (hn : 3 ≤ n) (ht : 0 < t) (cop : t.Coprime n)
    (A : Mat n p) (tr : A.trace = 0)
    (wt : ∀ i j, A i j ≠ 0 →
      2 * (t : ℤ) ≤ (n : ℤ) * (A i j).valuation + j.val - i.val) :
    Matrix.diagonal (fun i => A i i) ∈ Submodule.span ℤ_[p]
      {Z : Mat n p | ∃ X Y : Mat n p, good t X ∧ good t Y ∧ X * Y - Y * X = Z} := by
  classical
  let S := Submodule.span ℤ_[p]
    {Z : Mat n p | ∃ X Y : Mat n p, good t X ∧ good t Y ∧ X * Y - Y * X = Z}
  obtain ⟨_, q, _, _, _, _, hq, least, _⟩ :=
    diagonal hn t ht cop (⟨0, by omega⟩ : Fin n) (p : ℚ_[p])
  let f := algebraMap ℤ_[p] ℚ_[p]
  let c := (p : ℚ_[p]) ^ q
  have pn : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have cn : c ≠ 0 := pow_ne_zero q pn
  have factor (i : Fin n) : ∃ u : ℤ_[p], A i i = c * f u := by
    by_cases h : A i i = 0
    · exact ⟨0, by simp [h]⟩
    have hw := wt i i h
    have he : (q : ℤ) ≤ (A i i).valuation := by
      have hv : 0 ≤ (A i i).valuation := by
        by_contra! bad
        have hm := mul_neg_of_pos_of_neg (show (0 : ℤ) < n by omega) bad
        omega
      have hh : 2 * (t : ℤ) ≤ (n : ℤ) * ((A i i).valuation.toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hv]
        omega
      have hh' : 2 * t ≤ n * (A i i).valuation.toNat := by exact_mod_cast hh
      have := least _ hh'
      omega
    have bound : ‖A i i / (p : ℚ_[p]) ^ q‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.mpr (pow_ne_zero q pn)), ← zpow_natCast,
        Padic.norm_eq_zpow_neg_valuation h,
        Padic.norm_eq_zpow_neg_valuation (zpow_ne_zero _ pn),
        Padic.valuation_zpow, Padic.valuation_p, mul_one,
        zpow_le_zpow_iff_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt :
          (1 : ℝ) < p)]
      exact neg_le_neg he
    refine ⟨⟨A i i / c, bound⟩, ?_⟩
    change A i i = c * (A i i / c)
    exact (mul_div_cancel₀ _ cn).symm
  choose v hv using factor
  have sum : ∑ i, v i = 0 := by
    have inj : Function.Injective f := fun _ _ e => Subtype.ext e
    apply inj
    apply mul_left_cancel₀ cn
    rw [map_sum, map_zero, mul_zero, Finset.mul_sum]
    simp_rw [← hv]
    exact tr
  let D : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] Mat n p :=
    { toFun := fun u => Matrix.diagonal (fun i => c * f (u i))
      map_add' := by
        intro u w
        ext i j
        by_cases h : i = j <;> simp [Matrix.diagonal_apply, h, mul_add]
      map_smul' := by
        intro r u
        ext i j
        by_cases h : i = j
        · subst j
          simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Pi.smul_apply,
            RingHom.id_apply, smul_eq_mul, map_mul]
          change c * (f r * f (u i)) = f r * (c * f (u i))
          exact mul_left_comm _ _ _
        · simp [Matrix.diagonal_apply, h] }
  have edges : Submodule.span ℤ_[p] (Set.range (fun i : Fin n =>
      basis ℤ_[p] i - basis ℤ_[p] ⟨(i.val + t) % n, Nat.mod_lt _ (by omega)⟩))
      ≤ S.comap D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨k, r, x, y, hk, ne, hr, lr, _, hx, hy, _, _, bracket⟩ :=
      diagonal hn t ht cop i (p : ℚ_[p])
    have eq : r = q := le_antisymm (lr _ hq) (least _ hr)
    rw [eq] at bracket
    have ek : (⟨(i.val + t) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = k :=
      Fin.ext hk.symm
    change D (basis ℤ_[p] i - basis ℤ_[p]
      (⟨(i.val + t) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)) ∈ S
    rw [ek]
    apply Submodule.subset_span
    refine ⟨(p : ℚ_[p]) ^ x • E i k, (p : ℚ_[p]) ^ y • E k i,
      single_good t x i k ne.symm hx.ge, single_good t y k i ne hy, ?_⟩
    have db (j : Fin n) : D (basis ℤ_[p] j) = c • E j j := by
      change Matrix.diagonal (fun a => c * f (basis ℤ_[p] j a)) = c • E j j
      ext a b
      by_cases h : a = j
      · subst a
        by_cases hb : b = j
        · subst b
          simp [Matrix.diagonal_apply, basis, E]
        · simp [Matrix.diagonal_apply, basis, E, hb, Ne.symm hb]
      · simp [Matrix.diagonal_apply, basis, E, h, Ne.symm h]
    rw [bracket, map_sub, db, db, smul_sub] <;> rfl
  have mem : D v ∈ S := edges (cycle_span hn cop v sum)
  have eq : D v = Matrix.diagonal (fun i => A i i) := by
    change Matrix.diagonal (fun i => c * f (v i)) = _
    simp_rw [← hv]
  rw [eq] at mem
  exact mem

end Q473.PadicDiag498
