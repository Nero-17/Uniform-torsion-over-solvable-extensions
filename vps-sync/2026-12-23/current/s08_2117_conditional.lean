import Mathlib

namespace Q473Plus.S08

theorem conditional2117 {K : Type*} [Field K]
    (P : K → ℤ → Prop) (v : K → ℤ)
    (zero : ∀ z, P 0 z)
    (ord : ∀ y : K, y ≠ 0 → ∀ z, P y z ↔ z ≤ v y)
    (add : ∀ y w z, P y z → P w z → P (y + w) z)
    (mul : ∀ y w a b, P y a → P w b → P (y * w) (a + b))
    (pow : ∀ y a, P y a → ∀ i : ℕ, P (y ^ i) ((i : ℤ) * a))
    (vp : ∀ y : K, y ≠ 0 → ∀ i : ℕ, v (y ^ i) = (i : ℤ) * v y)
    (vm : ∀ y w : K, y ≠ 0 → w ≠ 0 → v (y * w) = v y + v w)
    (x q : K) (hq : q ≠ 0) (n D : ℕ) (B : ℤ) (hB : 0 ≤ B) (hQ : v q < B)
    (c b : ℕ → K) (e : ℕ → ℕ)
    (he : ∀ i < n, e i ≤ D)
    (hc : ∀ i < n, P (c i * q ^ e i) 0)
    (root : x ^ n = ∑ i ∈ Finset.range n, c i * x ^ i)
    (hb : ∀ i < n, P (b i) 0) :
    P x (-(D : ℤ) * B) ∧
    P (∑ i ∈ Finset.range n, b i * x ^ i) ((n : ℤ) * (-(D : ℤ) * B)) := by
  have weaken : ∀ y a z, P y a → z ≤ a → P y z := by
    intro y a z ha hz
    by_cases hy : y = 0
    · subst y
      exact zero _
    exact (ord y hy z).mpr (hz.trans ((ord y hy a).mp ha))
  have sum : ∀ (s : Finset ℕ) (f : ℕ → K) z,
      (∀ i ∈ s, P (f i) z) → P (∑ i ∈ s, f i) z := by
    intro s f z
    induction s using Finset.induction_on with
    | empty => intro _; simpa using zero z
    | @insert i s hi ih =>
      intro h
      rw [Finset.sum_insert hi]
      exact add _ _ _ (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
  let L := -(D : ℤ) * B
  have hL : L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by simp) hB
  have coeff (i : ℕ) (hi : i < n) : P (c i) L := by
    by_cases h : c i = 0
    · rw [h]
      exact zero _
    have hq' := pow_ne_zero (e i) hq
    have hm := (ord _ (mul_ne_zero h hq') 0).mp (hc i hi)
    rw [vm _ _ h hq', vp _ hq] at hm
    have ht := mul_le_mul_of_nonneg_left hQ.le (Int.ofNat_nonneg (e i))
    have hu := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (he i hi)) hB
    apply (ord _ h _).mpr
    dsimp [L]
    linarith
  have hx : P x L := by
    by_cases h : x = 0
    · rw [h]
      exact zero _
    apply (ord _ h _).mpr
    by_contra! bad
    have htop : P (x ^ n) ((n : ℤ) * v x + 1) := by
      rw [root]
      apply sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      apply weaken _ _ _ (mul _ _ _ _ (coeff i hi')
        (pow x _ ((ord x h _).mpr le_rfl) i))
      have step := mul_le_mul_of_nonpos_right
        (show (i : ℤ) + 1 ≤ (n : ℤ) by omega) (bad.le.trans hL)
      linarith
    have hh := (ord _ (pow_ne_zero n h) _).mp htop
    rw [vp x h] at hh
    omega
  refine ⟨hx, sum _ _ _ ?_⟩
  intro i hi
  have hi' := Finset.mem_range.mp hi
  apply weaken _ _ _ (mul _ _ _ _ (hb i hi') (pow x L hx i))
  rw [zero_add]
  exact mul_le_mul_of_nonpos_right (Int.ofNat_le.mpr hi'.le) hL

end Q473Plus.S08
