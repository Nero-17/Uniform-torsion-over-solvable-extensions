import Mathlib

namespace Q473Plus.Surface498a

variable {n : ℕ} {R : Type*} [CommRing R]

def entry (i j : Fin n) (r : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun x y => if x = i ∧ y = j then r else 0

theorem product (i j k l : Fin n) (r s : R) :
    entry i j r * entry k l s =
      if j = k then entry i l (r*s) else 0 := by
  ext x y
  by_cases h : j = k
  · subst k
    by_cases hx : x = i <;> by_cases hy : y = l <;>
      simp [entry, Matrix.mul_apply, hx, hy, ite_mul, mul_ite]
  · simp [h, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : z = j
    · subst z
      simp [entry, h]
    · simp [entry, hz]

theorem exceptional (hn : 3 ≤ n) (i j : Fin n) (hij : i ≠ j)
    (t d : ℕ) (hd : 2*t ≤ d)
    (htj : (i.val + t) % n = j.val)
    (hdj : (i.val + d) % n = j.val) (p : R) :
    ∃ (a : Fin n) (x y : ℕ), a ≠ i ∧ a ≠ j ∧
      n*x + j.val = i.val + t ∧ n*y = d-t ∧ t ≤ n*y ∧
      n*(x+y) + j.val = i.val + d ∧
      entry i j (p^x) * (entry j j (p^y) - entry a a (p^y)) -
      (entry j j (p^y) - entry a a (p^y)) * entry i j (p^x) =
      entry i j (p^(x+y)) := by
  have third : ∃ a : Fin n, a ≠ i ∧ a ≠ j := by
    have aux : ∃ k : ℕ, k < n ∧ k ≠ i.val ∧ k ≠ j.val := by
      by_cases h0 : 0 ≠ i.val ∧ 0 ≠ j.val
      · exact ⟨0, by omega, h0⟩
      by_cases h1 : 1 ≠ i.val ∧ 1 ≠ j.val
      · exact ⟨1, by omega, h1⟩
      exact ⟨2, by omega, by omega, by omega⟩
    obtain ⟨k, hk, hi, hj⟩ := aux
    exact ⟨⟨k, hk⟩, fun e => hi (congrArg Fin.val e), fun e => hj (congrArg Fin.val e)⟩
  obtain ⟨a, hai, haj⟩ := third
  let x := (i.val + t) / n
  let z := (i.val + d) / n
  have hx : n*x + j.val = i.val + t := by
    rw [← htj]
    exact Nat.div_add_mod _ _
  have hz : n*z + j.val = i.val + d := by
    rw [← hdj]
    exact Nat.div_add_mod _ _
  have hxz : x ≤ z := Nat.div_le_div_right (by omega)
  let y := z - x
  have hxy : x + y = z := Nat.add_sub_of_le hxz
  have hsum : n*(x+y) + j.val = i.val + d := by rw [hxy, hz]
  have hy : n*y = d-t := by
    rw [Nat.mul_add] at hsum
    omega
  refine ⟨a, x, y, hai, haj, hx, hy, by omega, hsum, ?_⟩
  simp [mul_sub, sub_mul, product, haj.symm, hij.symm, hai, pow_add]

end Q473Plus.Surface498a
