import Vol473Factors

namespace Q473Plus.Cad

theorem vol473Boundary {R : Type*} [CommRing R] {I : Type*} [Fintype I]
    (z : R) (x : I → R) (v : I → ℕ) (e l : ℕ)
    (h : ∀ i, z ^ (e * v i) ∣ x i) :
    z ^ (l * (e * ∑ i, v i)) ∣ (∏ i, x i) ^ l := by
  choose y hy using h
  refine ⟨(∏ i, y i) ^ l, ?_⟩
  simp_rw [hy]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_pow,
    ← Finset.mul_sum, ← pow_mul, Nat.mul_comm _ l]

end Q473Plus.Cad

