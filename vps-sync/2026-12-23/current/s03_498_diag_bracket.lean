import Mathlib

namespace Q473.CE74.Diagonal498

variable {n : ℕ} {R : Type*} [CommRing R]

def E (i j : Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a b => if a = i then if b = j then 1 else 0 else 0

lemma unit_mul (i j k : Fin n) :
    (E i j : Matrix (Fin n) (Fin n) R) * E j k = E i k := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · by_cases h : a = i <;> simp [E, h]
  · intro c _ hc
    simp [E, hc]
  · simp

lemma unit_trace (i j : Fin n) (h : i ≠ j) (r : R) :
    Matrix.trace (r • E i j : Matrix (Fin n) (Fin n) R) = 0 := by
  unfold Matrix.trace
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : a = i
  · subst a
    simp [Matrix.diag_apply, E, h]
  · simp [Matrix.diag_apply, E, ha]

/-- q is specified by the least-multiple characterization of ceiling. -/
theorem diagonal (hn : 3 ≤ n) (t : ℕ) (ht : 0 < t)
    (cop : Nat.Coprime t n) (i : Fin n) (p : R) :
    ∃ (k : Fin n) (q x y : ℕ), k.val = (i.val + t) % n ∧ k ≠ i ∧
      2*t ≤ n*q ∧ (∀ a : ℕ, 2*t ≤ n*a → q ≤ a) ∧ x + y = q ∧
      (n : ℤ) * x + k.val - i.val = t ∧
      (t : ℤ) ≤ (n : ℤ) * y + i.val - k.val ∧
      Matrix.trace (p^x • E i k : Matrix (Fin n) (Fin n) R) = 0 ∧
      Matrix.trace (p^y • E k i : Matrix (Fin n) (Fin n) R) = 0 ∧
      (p^x • E i k : Matrix (Fin n) (Fin n) R) * (p^y • E k i) -
        (p^y • E k i) * (p^x • E i k) = p^q • (E i i - E k k) := by
  have pos : 0 < n := by omega
  let k : Fin n := ⟨(i.val + t) % n, Nat.mod_lt _ pos⟩
  let x := (i.val + t) / n
  have div : k.val + n*x = i.val + t := Nat.mod_add_div _ _
  have ne : k ≠ i := by
    intro eq
    rw [eq] at div
    have dvd : n ∣ t := ⟨x, by omega⟩
    have h : n ∣ Nat.gcd t n := Nat.dvd_gcd dvd (dvd_refl n)
    rw [cop.gcd_eq_one] at h
    have := Nat.eq_one_of_dvd_one h
    omega
  let q := (2*t + n - 1) / n
  have bounds : 2*t ≤ n*q ∧ n*q < 2*t+n := by
    have h : (2*t+n-1) % n + n*q = 2*t+n-1 := Nat.mod_add_div _ _
    have rem := Nat.mod_lt (2*t+n-1) pos
    omega
  have least (a : ℕ) (ha : 2*t ≤ n*a) : q ≤ a := by
    by_contra bad
    have h := Nat.mul_le_mul_left n (show a+1 ≤ q by omega)
    rw [Nat.mul_succ] at h
    omega
  have hx : x ≤ q := by
    by_contra bad
    have h := Nat.mul_le_mul_left n (show q+1 ≤ x by omega)
    rw [Nat.mul_succ] at h
    have := i.isLt
    omega
  let y := q - x
  have xy : x + y = q := Nat.add_sub_of_le hx
  have sum : n*x + n*y = n*q := by rw [← Nat.mul_add, xy]
  refine ⟨k, q, x, y, rfl, ne, bounds.1, least, xy, ?_, ?_,
    unit_trace i k ne.symm _, unit_trace k i ne _, ?_⟩
  · have h : n*x + k.val = t + i.val := by omega
    apply sub_eq_iff_eq_add.mpr
    exact_mod_cast h
  · have h : t + k.val ≤ n*y + i.val := by omega
    apply le_sub_iff_add_le.mpr
    exact_mod_cast h
  · rw [smul_mul_assoc, mul_smul_comm, unit_mul, smul_mul_assoc,
      mul_smul_comm, unit_mul, smul_smul, smul_smul, mul_comm (p^y) (p^x),
      ← pow_add, xy, smul_sub]

end Q473.CE74.Diagonal498
