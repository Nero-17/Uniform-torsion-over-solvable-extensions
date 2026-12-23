import Mathlib

namespace Q473Plus.Coordinates2228

variable {R I J : Type*} [CommRing R] [Fintype I]

theorem change_basis (p : R) (n c : ℕ) (hn : 2 ≤ n)
    (a : I → R) (A B : I → Matrix J J R) (X : Matrix J J R)
    (old : ∀ i j, ∑ k, a k * A k i j = p ^ c * X i j)
    (close : ∀ k i j, p ^ (n + c) ∣ B k i j - A k i j)
    (small : ∀ i j, p ^ 2 ∣ X i j) :
    ∃ Y : Matrix J J R, ∀ i j,
      (∑ k, a k * B k i j) = p ^ c * Y i j ∧
      p ^ n ∣ Y i j - X i j ∧ p ^ 2 ∣ Y i j := by
  classical
  have diff (i j : J) :
      p ^ (n + c) ∣ (∑ k, a k * B k i j) - p ^ c * X i j := by
    rw [← old i j, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (close k i j) _
  have witness (i j : J) : ∃ z : R, (∑ k, a k * B k i j) - p ^ c * X i j =
      p ^ (n + c) * z := diff i j
  choose d hd using witness
  refine ⟨Matrix.of fun i j => X i j + p ^ n * d i j, ?_⟩
  intro i j
  simp only [Matrix.of_apply]
  refine ⟨?_, ⟨d i j, by ring⟩, dvd_add (small i j)
    (dvd_mul_of_dvd_left (pow_dvd_pow p hn) _)⟩
  have h := hd i j
  rw [pow_add] at h
  linear_combination h

end Q473Plus.Coordinates2228
