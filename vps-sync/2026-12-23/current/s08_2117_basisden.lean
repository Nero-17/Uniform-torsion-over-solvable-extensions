import s08_2117_conditional

namespace Q473Plus.S08

theorem basisden2117 {J : Type*} [Fintype J] {K : Type*} [Field K]
    (P : K → ℤ → Prop) (v : K → ℤ)
    (zero : ∀ z, P 0 z)
    (ord : ∀ y : K, y ≠ 0 → ∀ z, P y z ↔ z ≤ v y)
    (add : ∀ y w z, P y z → P w z → P (y + w) z)
    (mul : ∀ y w a b, P y a → P w b → P (y * w) (a + b))
    (pow : ∀ y a, P y a → ∀ i : ℕ, P (y ^ i) ((i : ℤ) * a))
    (vp : ∀ y : K, y ≠ 0 → ∀ i : ℕ, v (y ^ i) = (i : ℤ) * v y)
    (vm : ∀ y w : K, y ≠ 0 → w ≠ 0 → v (y * w) = v y + v w)
    (x q : K) (hq : q ≠ 0) (n D : ℕ) (C t : ℤ)
    (hB : 0 ≤ C * (t + 1)) (hQ : v q < C * (t + 1))
    (c : ℕ → K) (e : ℕ → ℕ)
    (he : ∀ i < n, e i ≤ D)
    (hc : ∀ i < n, P (c i * q ^ e i) 0)
    (root : x ^ n = ∑ i ∈ Finset.range n, c i * x ^ i)
    (E : ℕ) (b : J → ℕ → K) (inv : J)
    (clearDen : ∀ j i, i < n → P (b j i * q ^ E) 0) :
    P x (-(D : ℤ) * (C * (t + 1))) ∧
    P (∑ i ∈ Finset.range n, b inv i * x ^ i)
      (-((n : ℤ) * D + E) * (C * (t + 1))) ∧
    ∀ j, P (∑ i ∈ Finset.range n, b j i * x ^ i)
      (-((n : ℤ) * D + E) * (C * (t + 1))) := by
  let B := C * (t + 1)
  have cleared (j : J) := conditional2117 P v zero ord add mul pow vp vm
    x q hq n D B hB hQ c (fun i => b j i * q ^ E) e he hc root (clearDen j)
  have bound (j : J) : P (∑ i ∈ Finset.range n, b j i * x ^ i)
      (-((n : ℤ) * D + E) * B) := by
    let y := ∑ i ∈ Finset.range n, b j i * x ^ i
    change P y _
    by_cases hy : y = 0
    · rw [hy]
      exact zero _
    have eq : (∑ i ∈ Finset.range n, b j i * q ^ E * x ^ i) = y * q ^ E := by
      unfold y
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
    have hm := (cleared j).2
    rw [eq] at hm
    have hn := pow_ne_zero E hq
    have hv := (ord _ (mul_ne_zero hy hn) _).mp hm
    rw [vm _ _ hy hn, vp _ hq] at hv
    have ht := mul_le_mul_of_nonneg_left (show v q ≤ B from hQ.le) (Int.ofNat_nonneg E)
    apply (ord _ hy _).mpr
    linarith only [hv, ht]
  exact ⟨(cleared inv).1, bound inv, bound⟩

end Q473Plus.S08
