import Mathlib

-- Q models the layer ℓ^a D / ℓ^(a+1) D.  The elements c i are
-- commutators in the layer subgroup and b i are the scaled bracket classes.
theorem commutator_cover_2199
    {R Q G I : Type*} [CommRing R] [AddCommGroup Q] [Module R Q] [Group G]
    (l : R) (repr : ∀ r : R, ∃ n : ℕ, ∃ t : R, r = (n : R) + l * t)
    (deep : ∀ y : Q, l • y = 0)
    (corr : G → Q) (mul : ∀ g h, corr (g * h) = corr g + corr h)
    (c : I → G) (b : I → Q) (hc : ∀ i, corr (c i) = b i)
    (s : List I) (x : Q)
    (span : ∃ r : I → R, x = (s.map fun i => r i • b i).sum) :
    ∃ n : I → ℕ, corr (s.map fun i => c i ^ n i).prod = x := by
  obtain ⟨r, rfl⟩ := span
  choose n t ht using fun i => repr (r i)
  have one : corr 1 = 0 := by
    have h := mul 1 1
    rw [one_mul] at h
    exact add_left_cancel (h.symm.trans (add_zero (corr 1)).symm)
  have power (i : I) (k : ℕ) : corr (c i ^ k) = k • b i := by
    induction k with
    | zero => simp [one]
    | succ k ih => rw [pow_succ, mul, ih, hc, succ_nsmul]
  have term (i : I) : corr (c i ^ n i) = r i • b i := by
    rw [power, ht i, add_smul, mul_smul, deep, add_zero, Nat.cast_smul_eq_nsmul]
  refine ⟨n, ?_⟩
  induction s with
  | nil => simp [one]
  | cons i s ih => rw [List.map_cons, List.prod_cons, mul, term, ih,
      List.map_cons, List.sum_cons]
