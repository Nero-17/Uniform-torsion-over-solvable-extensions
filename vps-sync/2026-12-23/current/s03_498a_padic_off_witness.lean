import s03_498a_weight_min
import s03_498a_ordinary_bracket
import s03_498a_conditional

namespace Q473.Off498
open Q473.S03Ordinary Q473Plus.Surface498a
variable {n p t : ℕ} [Fact p.Prime]

def good (t : ℕ) (M : Matrix (Fin n) (Fin n) ℚ_[p]) : Prop :=
  M.trace = 0 ∧ ∀ r c, M r c ≠ 0 →
    (t : ℤ) ≤ (n : ℤ) * (M r c).valuation + c.val - r.val

lemma powerVal (x : ℕ) (u : ℚ_[p]) (hu : ‖u‖ ≤ 1)
    (h : u * (p : ℚ_[p]) ^ x ≠ 0) :
    (x : ℤ) ≤ (u * (p : ℚ_[p]) ^ x).valuation := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have he : ‖u * (p : ℚ_[p]) ^ x‖ ≤ ‖(p : ℚ_[p]) ^ x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hu
  rw [Padic.norm_eq_zpow_neg_valuation h,
      Padic.norm_eq_zpow_neg_valuation (pow_ne_zero x hp),
      zpow_le_zpow_iff_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt :
        (1 : ℝ) < p), neg_le_neg_iff] at he
  have hx : ((p : ℚ_[p]) ^ x).valuation = (x : ℤ) := by
    rw [← zpow_natCast, Padic.valuation_zpow, Padic.valuation_p, mul_one]
  exact hx.symm.le.trans he

lemma singleGood (i j : Fin n) (x : ℕ) (u : ℚ_[p]) (hu : ‖u‖ ≤ 1)
    (hw : (t : ℤ) ≤ (n : ℤ) * x + j.val - i.val)
    (tr : (unitAt i j (u * (p : ℚ_[p]) ^ x)).trace = 0) :
    good t (unitAt i j (u * (p : ℚ_[p]) ^ x)) := by
  refine ⟨tr, ?_⟩
  intro r c h
  by_cases e : r = i ∧ c = j
  · rcases e with ⟨rfl, rfl⟩
    simp only [unitAt, Matrix.of_apply, eq_self, and_self, ↓reduceIte] at h ⊢
    have hv := mul_le_mul_of_nonneg_left (powerVal x u hu h) (Int.natCast_nonneg n)
    omega
  · simp [unitAt, e] at h

lemma diagTrace (a : Fin n) (z : ℚ_[p]) : (entry a a z).trace = z := by
  simp [Matrix.trace, Matrix.diag_apply, entry]

theorem witness (hn : 3 ≤ n) (ht : 0 < t) (hc : t.Coprime n)
    (i j : Fin n) (hij : i ≠ j) (z : ℚ_[p])
    (hz : z = 0 ∨ 2 * (t : ℤ) ≤ (n : ℤ) * z.valuation + j.val - i.val) :
    ∃ X Y : Matrix (Fin n) (Fin n) ℚ_[p], good t X ∧ good t Y ∧
      X * Y - Y * X = entry i j z := by
  obtain ⟨q, hleast, _, u, hu⟩ := Weight498A.weight_min hn ht i j hij z hz
  have hq : 2 * (t : ℤ) ≤ (n : ℤ) * q + j.val - i.val := hleast.1
  have ub : ‖(u : ℚ_[p])‖ ≤ 1 := u.property
  let k : Fin n := ⟨(i.val+t)%n, Nat.mod_lt _ (by omega)⟩
  by_cases hkj : k = j
  · let d := n*q + j.val - i.val
    have hd : 2*t ≤ d := by unfold d; omega
    have ed : i.val + d = n*q + j.val := by unfold d; omega
    have hmod : (i.val + d) % n = j.val := by
      rw [ed, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    obtain ⟨a,x,y,hai,haj,hx,_,hy,hs,_⟩ :=
      exceptional hn i j hij t d hd (congrArg Fin.val hkj) hmod (p : ℚ_[p])
    have eq : x+y = q := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n)
      (show n*(x+y) = n*q by omega)
    let w := (u : ℚ_[p]) * (p : ℚ_[p]) ^ y
    refine ⟨entry i j ((p : ℚ_[p]) ^ x), entry j j w - entry a a w, ?_, ?_, ?_⟩
    · have hxi : (n : ℤ)*x + j.val = i.val + (t : ℤ) := by exact_mod_cast hx
      have h := singleGood (t := t) i j x (1 : ℚ_[p]) (by simp) (by omega)
        (trace_off _ _ _ hij)
      rw [one_mul] at h
      exact h
    · refine ⟨by rw [Matrix.trace_sub, diagTrace, diagTrace, sub_self], ?_⟩
      intro r c h
      have hy' : (t : ℤ) ≤ (n : ℤ)*y := by exact_mod_cast hy
      by_cases e : r = j ∧ c = j
      · rcases e with ⟨er, ec⟩
        subst r; subst c
        have he : (entry j j w - entry a a w) j j = w := by simp [entry, Ne.symm haj]
        rw [he] at h ⊢
        have hv := mul_le_mul_of_nonneg_left (powerVal y _ ub h) (Int.natCast_nonneg n)
        unfold w at h ⊢
        omega
      by_cases f : r = a ∧ c = a
      · rcases f with ⟨er, ec⟩
        subst r; subst c
        have he : (entry j j w - entry a a w) a a = -(u : ℚ_[p]) * (p : ℚ_[p]) ^ y := by
          simp [entry, haj, w]
        rw [he] at h ⊢
        have hv := mul_le_mul_of_nonneg_left
          (powerVal y (-(u : ℚ_[p])) (by simpa using ub) h) (Int.natCast_nonneg n)
        omega
      · simp [entry, e, f] at h
    · have ew : (p : ℚ_[p]) ^ x * w = z := by
        rw [hu, ← eq, pow_add]
        unfold w
        ring
      simp [mul_sub, sub_mul, product, Ne.symm haj, Ne.symm hij, hai, ew]
  · obtain ⟨x,y,_,hx,hy,tx,ty,br⟩ :=
      ordinary hn t q ht hc i j k hij rfl hkj hq (p : ℚ_[p]) (u : ℚ_[p])
    refine ⟨unitAt i k ((p : ℚ_[p]) ^ x), unitAt k j ((u : ℚ_[p]) * (p : ℚ_[p]) ^ y), ?_, singleGood k j y _ ub hy ty, ?_⟩
    · have h := singleGood (t := t) i k x (1 : ℚ_[p]) (by simp) hx.ge
        (by simpa only [one_mul] using tx)
      rw [one_mul] at h
      exact h
    · rw [hu, mul_comm ((p : ℚ_[p]) ^ q)]
      exact br

end Q473.Off498
