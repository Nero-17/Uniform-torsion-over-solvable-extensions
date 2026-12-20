import ITateProd

namespace Q473.ITateProd

theorem level_surj (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {p : ℕ} (h : Function.Surjective (fun x : M => p • x))
    (n : ℕ) (x : M) (hx : p ^ n • x = 0) :
    ∃ y : tower R p M, y.val n = x := by
  choose f hf using h
  have hf' (z : M) : p • f z = z := hf z
  let a : ℕ → M := fun k =>
    if k < n then p ^ (n - k) • x else f^[k - n] x
  have low (k : ℕ) (hk : k ≤ n) : a k = p ^ (n - k) • x := by
    rcases lt_or_eq_of_le hk with hl | rfl
    · exact if_pos hl
    · simp [a]
  have high (k : ℕ) (hk : n ≤ k) : a k = f^[k - n] x :=
    if_neg (Nat.not_lt.mpr hk)
  refine ⟨⟨a, ?_, ?_⟩, ?_⟩
  · rw [low 0 (Nat.zero_le n), Nat.sub_zero, hx]
  · intro k
    by_cases hk : k < n
    · rw [low (k + 1) hk, low k hk.le,
        show n - k = n - (k + 1) + 1 by omega, pow_succ', mul_smul]
    · rw [high (k + 1) (by omega), high k (by omega),
        show k + 1 - n = k - n + 1 by omega, Function.iterate_succ_apply', hf']
  · change a n = x
    simp [a]

end Q473.ITateProd
