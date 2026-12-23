import Mathlib

namespace Q473.S03Ordinary

variable {R : Type*} [CommRing R] {n : ℕ}

def unitAt (i j : Fin n) (a : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c => if r = i ∧ c = j then a else 0

lemma trace_off (i j : Fin n) (a : R) (h : i ≠ j) :
    (unitAt i j a).trace = 0 := by
  unfold Matrix.trace
  apply Finset.sum_eq_zero
  intro r _
  have hr : ¬ (r = i ∧ r = j) := fun e => h (e.1.symm.trans e.2)
  simp [Matrix.diag_apply, unitAt, hr]

theorem ordinary (hn : 3 ≤ n) (t q : ℕ) (_ht : 0 < t) (hc : t.Coprime n)
    (i j k : Fin n) (hij : i ≠ j) (hk : k.val = (i.val+t)%n)
    (hkj : k ≠ j) (hq : (n : ℤ)*q + j.val - i.val ≥ 2*(t : ℤ))
    (p u : R) :
    ∃ x y : ℕ, x+y=q ∧ (n : ℤ)*x + k.val - i.val = t ∧
      (n : ℤ)*y + j.val - k.val ≥ t ∧
      (unitAt i k (p^x)).trace = 0 ∧ (unitAt k j (u*p^y)).trace = 0 ∧
      unitAt i k (p^x) * unitAt k j (u*p^y) -
        unitAt k j (u*p^y) * unitAt i k (p^x) = unitAt i j (u*p^q) := by
  let x := (i.val+t)/n
  have hx : k.val + n*x = i.val+t := by
    rw [hk]
    exact Nat.mod_add_div _ _
  have hik : i ≠ k := by
    intro e
    have ev := congrArg Fin.val e
    have hd : n ∣ t := ⟨x, by omega⟩
    have h1 := Nat.dvd_gcd hd (dvd_refl n)
    rw [hc.gcd_eq_one] at h1
    have := Nat.eq_one_of_dvd_one h1
    omega
  have hx' : (n : ℤ)*x + k.val - i.val = t := by
    have hem : (k.val : ℤ) + (n : ℤ)*x = i.val + (t : ℤ) := by exact_mod_cast hx
    omega
  have hxq : x ≤ q := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left n (show q+1 ≤ x by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    have hmul' : (n : ℤ)*q + n ≤ (n : ℤ)*x := by exact_mod_cast hmul
    omega
  let y := q-x
  have hxy : x+y=q := Nat.add_sub_of_le hxq
  refine ⟨x, y, hxy, hx', ?_, trace_off _ _ _ hik, trace_off _ _ _ hkj, ?_⟩
  · rw [← hxy, Nat.cast_add, mul_add] at hq
    omega
  · ext r c
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    have rev : ∑ l, unitAt k j (u*p^y) r l * unitAt i k (p^x) l c = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      by_cases e : l = i
      · subst l
        simp [unitAt, hij]
      · simp [unitAt, e]
    rw [rev, sub_zero, Finset.sum_eq_single k]
    · by_cases er : r = i <;> by_cases ec : c = j <;>
        simp [unitAt, er, ec, ← hxy, pow_add] <;> ring
    · intro l _ hl
      simp [unitAt, hl]
    · simp

end Q473.S03Ordinary
