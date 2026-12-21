import CubeLayer90

namespace Q473Plus.Lie.Grid.Model

variable {R S : Type*} [Ring R] [Ring S] [CharP S 3]

theorem pow_layer90 (ρ : R →+* S) (A X : R) (n : ℕ)
    (hn : 1 ≤ n) (h : A = 1 + (3:R)^n * X) (m : ℕ) :
    ∃ Y : R, A^m = 1 + (3:R)^n * Y ∧ ρ Y = (m : S) * ρ X := by
  have h3 : (3 : S) = 0 := by simpa using (CharP.cast_eq_zero S 3)
  induction m with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨Y,hY,hy⟩ := ih
    refine ⟨Y + X + Y * ((3:R)^n * X), ?_, ?_⟩
    · rw [pow_succ, hY, h]
      noncomm_ring
    · simp only [map_add, map_mul, map_pow, map_ofNat, h3,
        zero_pow (by omega : n ≠ 0), zero_mul, mul_zero, add_zero, hy,
        Nat.cast_succ, add_mul, one_mul]

theorem prime_to_three_nonzero90 (x : S) (hx : x ≠ 0) (m : ℕ) (hm : ¬ 3 ∣ m) :
    (m : S) * x ≠ 0 := by
  have h3 : (3 : S) = 0 := by simpa using (CharP.cast_eq_zero S 3)
  have hc : (m : S) = ((m % 3 : ℕ) : S) := by
    have he := congrArg (fun k : ℕ => (k : S)) (Nat.mod_add_div m 3)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h3, zero_mul, add_zero] using he.symm
  have hr : m % 3 ≠ 0 := fun h => hm (Nat.dvd_of_mod_eq_zero h)
  rw [hc]
  rcases (show m % 3 = 1 ∨ m % 3 = 2 by omega) with h | h
  · simpa [h] using hx
  · rw [h, Nat.cast_ofNat]
    intro bad
    have he : (3:S) * x = (2:S) * x + x := by noncomm_ring
    rw [h3, zero_mul, bad, zero_add] at he
    exact hx he.symm

theorem cube_coprime_nontrivial90 (ρ : R →+* S)
    (cancel : ∀ z : R, (3:R) * z = 0 → z = 0)
    (A X : R) (n : ℕ) (hn : 1 ≤ n) (h : A = 1 + (3:R)^n * X)
    (hx : ρ X ≠ 0) (a m : ℕ) (hm : ¬ 3 ∣ m) : A^(3^a*m) ≠ 1 := by
  obtain ⟨Y,hY,Z,hZ⟩ := cube_iter90 A X n hn h a
  obtain ⟨W,hW,hw⟩ := pow_layer90 ρ _ Y (n+a) (by omega) hY m
  have h3 : (3 : S) = 0 := by simpa using (CharP.cast_eq_zero S 3)
  have hy : ρ Y = ρ X := by rw [hZ, map_add, map_mul, map_ofNat, h3, zero_mul, add_zero]
  have hc : ∀ k : ℕ, (3:R)^k * W = 0 → W = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact fun hk => ih (cancel _ hk)
  rw [pow_mul, hW]
  intro he
  have hw0 : W = 0 := hc (n+a) (add_left_cancel (he.trans (add_zero (1:R)).symm))
  rw [hw0, map_zero, hy] at hw
  exact prime_to_three_nonzero90 _ hx m hm hw.symm

end Q473Plus.Lie.Grid.Model
