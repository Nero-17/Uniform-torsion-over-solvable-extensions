import Mathlib

namespace Q473.CE74.FiniteLog
variable {R : Type*} [Ring R] [Algebra ℚ R]

def terminatingLog (x : R) (d : ℕ) : R :=
  x + x ^ 2 * ∑ j ∈ Finset.range d,
    (((-1 : ℚ) ^ (j + 1)) / (j + 2 : ℚ)) • x ^ j

private theorem descend {x : R} (hx : IsNilpotent x)
    (step : ∀ k : ℕ, x ^ (k + 2) = 0 → x ^ (k + 1) = 0) : x = 0 := by
  obtain ⟨n, hn⟩ := hx
  have h : x ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
  clear hn
  induction n with
  | zero => simpa using h
  | succ n ih => exact ih (step n h)

theorem log_eq_zero_iff {x : R} (hx : IsNilpotent x) (d : ℕ) :
    terminatingLog x d = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply descend hx
    intro k hk
    have e := congrArg (fun z : R => x ^ k * z) h
    dsimp [terminatingLog] at e
    rw [mul_add, ← mul_assoc, ← pow_add, hk, zero_mul, add_zero,
        mul_zero, ← pow_succ] at e
    exact e
  · rintro rfl
    simp [terminatingLog]

theorem finite_unipotent {a : R} (hx : IsNilpotent (a - 1)) (ha : IsOfFinOrder a) :
    a - 1 = 0 := by
  obtain ⟨n, hn, e⟩ := ha.exists_pow_eq_one
  apply descend hx
  intro k hk
  have step (j : ℕ) : (a - 1) ^ j * a = (a - 1) ^ j + (a - 1) ^ (j + 1) := by
    rw [pow_succ]; noncomm_ring
  have h (m : ℕ) : (a - 1) ^ k * a ^ m =
      (a - 1) ^ k + m • (a - 1) ^ (k + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ a, ← mul_assoc, ih, add_mul, smul_mul_assoc, step k,
        step (k + 1), hk, add_zero, succ_nsmul]
      ac_rfl
  have hz : n • (a - 1) ^ (k + 1) = 0 := by
    have eq := h n
    rw [e, mul_one] at eq
    exact add_left_cancel (eq.symm.trans (add_zero _).symm)
  rw [← Nat.cast_smul_eq_nsmul ℚ] at hz
  exact (smul_eq_zero.mp hz).resolve_left (by exact_mod_cast hn.ne')

theorem finite_iff_log_zero (a : R) (m : ℕ) (hm : 0 < m)
    (d : ℕ) (hd : (a ^ m - 1) ^ (d + 2) = 0) :
    IsOfFinOrder a ↔ terminatingLog (a ^ m - 1) d = 0 := by
  have hx : IsNilpotent (a ^ m - 1) := ⟨_, hd⟩
  rw [log_eq_zero_iff hx]
  exact ⟨fun h => finite_unipotent hx (isOfFinOrder_pow.mpr (Or.inl h)),
    fun h => isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, sub_eq_zero.mp h⟩⟩

end Q473.CE74.FiniteLog
