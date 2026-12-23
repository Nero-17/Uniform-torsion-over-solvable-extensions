import Mathlib

namespace Q473.CE74.Normalization
open IsLocalRing

variable {K ι : Type*} [Field K]

/-- The additive valuation is used only on nonzero inputs. -/
theorem normalize (R : Subring K) [IsLocalRing R] (v : K → ℚ)
    (mul : ∀ a b : K, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
    (integral : ∀ a : K, a ≠ 0 → (a ∈ R ↔ 0 ≤ v a))
    (positive : ∀ a : R, a.val ≠ 0 → (a ∈ maximalIdeal R ↔ 0 < v a.val))
    (p δ : K) (hp : p ≠ 0) (vp : v p = 1) (hd : δ ≠ 0)
    (n b : ℕ) (gap : 2 * v δ < ((n-b : ℕ) : ℚ))
    (T : Set (ι → K))
    (lower : ∀ z : ι → K, (∀ i, z i ∈ R) → δ • z ∈ T)
    (upper : ∀ z ∈ T, ∀ i, z i ∈ R)
    (x y : (ι → K) →ₗ[K] (ι → K))
    (err : ∀ t ∈ T, ∃ u ∈ T, (x-y) t = (p^(n-b)) • u)
    (e : ι → ι → K) (frame : ∀ i j, e j i ∈ R)
    (a d : ι) (c : K) (hc : c ≠ 0) (entry : x (e d) a = c)
    (least : ∀ i j, x (e j) i ≠ 0 → v c ≤ v (x (e j) i))
    (small : v c ≤ v δ) :
    (∀ z : ι → K, (∀ i, z i ∈ R) → ∀ i, ∃ r : R,
      r.val = (x-y) z i / c ∧ r ∈ maximalIdeal R) ∧
    ∃ A B : ι → ι → R,
      (∀ i j, (A i j).val = x (e j) i / c) ∧
      (∀ i j, (B i j).val = y (e j) i / c) ∧
      (∀ i j, residue R (A i j) = residue R (B i j)) ∧
      A a d = 1 ∧ residue R (B a d) = 1 := by
  have vpowers (m : ℕ) : v (p ^ m) = (m : ℚ) := by
    induction m with
    | zero =>
      have h := mul 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at h
      rw [pow_zero, Nat.cast_zero]
      linarith
    | succ m ih =>
      rw [pow_succ, mul _ _ (pow_ne_zero m hp) hp, ih, vp, Nat.cast_succ]
  have allErr (z : ι → K) (hz : ∀ i, z i ∈ R) (i : ι) :
      ∃ r : R, r.val = (x-y) z i / c ∧ r ∈ maximalIdeal R := by
    obtain ⟨u, hu, he⟩ := err _ (lower z hz)
    rw [map_smul] at he
    have hi : δ * (x-y) z i = p^(n-b) * u i := congrFun he i
    by_cases h : (x-y) z i = 0
    · exact ⟨0, by simp [h], Ideal.zero_mem _⟩
    have hq := div_ne_zero h hc
    have hu' : u i ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at hi
      exact mul_ne_zero hd h hi
    have hv := congrArg v hi
    rw [mul _ _ hd h, mul _ _ (pow_ne_zero _ hp) hu', vpowers] at hv
    have hnonneg := (integral _ hu').mp (upper u hu i)
    have hvq := mul _ _ hq hc
    rw [div_mul_cancel₀ _ hc] at hvq
    have hpos : 0 < v ((x-y) z i / c) := by linarith
    let r : R := ⟨_, (integral _ hq).mpr hpos.le⟩
    exact ⟨r, rfl, (positive r hq).mpr hpos⟩
  refine ⟨allErr, ?_⟩
  have hx (i j : ι) : x (e j) i / c ∈ R := by
    by_cases h : x (e j) i = 0
    · simp [h]
    have hv := mul _ _ (div_ne_zero h hc) hc
    rw [div_mul_cancel₀ _ hc] at hv
    exact (integral _ (div_ne_zero h hc)).mpr (by linarith [least i j h])
  let A : ι → ι → R := fun i j => ⟨_, hx i j⟩
  choose D hD hm using fun i j => allErr (e j) (fun k => frame k j) i
  let B : ι → ι → R := fun i j => A i j - D i j
  have red (i j : ι) : residue R (A i j) = residue R (B i j) := by
    dsimp [B]
    rw [map_sub, (residue_eq_zero_iff _).mpr (hm i j), sub_zero]
  have one : A a d = 1 := by
    apply Subtype.ext
    exact (show x (e d) a / c = 1 by rw [entry, div_self hc])
  refine ⟨A, B, fun _ _ => rfl, ?_, red, one, ?_⟩
  · intro i j
    change x (e j) i / c - (D i j).val = y (e j) i / c
    rw [hD]
    change x (e j) i / c - (x (e j) i - y (e j) i) / c = _
    rw [sub_div, sub_sub_cancel]
  · rw [← red, one, map_one]

end Q473.CE74.Normalization
#print axioms Q473.CE74.Normalization.normalize
