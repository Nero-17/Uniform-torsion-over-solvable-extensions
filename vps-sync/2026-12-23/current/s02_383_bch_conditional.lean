import Mathlib

namespace Q473Plus.BCH383

/-- The quadratic cross terms of exp X exp Y exp (-X) exp (-Y),
with the two half-squares for each letter already combined. -/
theorem quadratic_sign {R : Type*} [Ring R] (x y : R) :
    x*x + y*y + x*y + (x+y)*(-x) + y*(-y) = x*y - y*x := by
  noncomm_ring

variable {M : Type*} [AddCommGroup M]

/-- A right-nested Dynkin word with k brackets and k+1 letters. -/
def word (br : M → M → M) (v : ℕ → M) : ℕ → M
  | 0 => v 0
  | k+1 => br (v (k+1)) (word br v k)

theorem word_depth (F : ℤ → AddSubgroup M) (br : M → M → M)
    (d b : ℤ) (v : ℕ → M) (hv : ∀ j, v j ∈ F d)
    (loss : ∀ i j x y, x ∈ F i → y ∈ F j → br x y ∈ F (i+j-b))
    (k : ℕ) : word br v k ∈ F (((k : ℤ)+1)*d - (k : ℤ)*b) := by
  induction k with
  | zero => simpa [word] using hv 0
  | succ k ih =>
    rw [word, Nat.cast_succ]
    convert loss _ _ _ _ (hv (k+1)) ih using 2 <;> ring

/-- The scalar map loses at most three digits per letter. -/
theorem term_depth (F : ℤ → AddSubgroup M) (br : M → M → M)
    (d b : ℤ) (v : ℕ → M) (hv : ∀ j, v j ∈ F d)
    (loss : ∀ i j x y, x ∈ F i → y ∈ F j → br x y ∈ F (i+j-b))
    (k : ℕ) (c : M → M)
    (hc : ∀ i x, x ∈ F i → c x ∈ F (i-3*((k : ℤ)+1))) :
    c (word br v k) ∈ F (((k : ℤ)+1)*d - 3*((k : ℤ)+1) - (k : ℤ)*b) := by
  rw [sub_right_comm]
  exact hc _ _ (word_depth F br d b v hv loss k)

theorem uniform_bound (q d b : ℤ) (hq : 3 ≤ q) (hd : 3+b ≤ d) :
    3*d-9-2*b ≤ q*d-3*q-(q-1)*b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hd)]

/-- Any summation of the terms, including an enumeration of all
homogeneous Dynkin words, stays in the same closed ball. -/
theorem remainder_mem [TopologicalSpace M] {I : Type*}
    (F : ℤ → AddSubgroup M) (anti : Antitone F)
    (d b : ℤ) (hd : 3+b ≤ d)
    (closed : IsClosed (F (3*d-9-2*b) : Set M))
    (q : I → ℤ) (hq : ∀ i, 3 ≤ q i)
    (t : I → M) (ht : ∀ i, t i ∈ F (q i*d-3*q i-(q i-1)*b))
    (z : M) (hz : HasSum t z) : z ∈ F (3*d-9-2*b) := by
  apply closed.mem_of_tendsto hz
  apply Filter.Eventually.of_forall
  intro s
  exact (F _).sum_mem fun i _ => anti (uniform_bound _ _ _ (hq i) hd) (ht i)

end Q473Plus.BCH383
