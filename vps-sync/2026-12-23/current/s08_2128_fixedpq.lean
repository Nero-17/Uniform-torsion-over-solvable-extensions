import Mathlib

namespace Q473.CE74.FixedPQ

variable {K U I J L : Type*} [Field K] [Fintype U] [Fintype I]
  [Fintype J] [Fintype L] [DecidableEq I]

def affine (d : Matrix I J K) (a : I → J → U → K) (u : U → K) :
    Matrix I J K := Matrix.of fun i j => d i j + ∑ t, a i j t * u t

def err (d : Matrix I J K) (a : I → J → U → K)
    (e : Matrix L I K) (b : L → I → U → K)
    (P : Matrix J I K) (Q : Matrix I L K) (u : U → K) :=
  affine d a u * P + Q * affine e b u - 1

variable (V : ℤ → AddSubgroup K)
  (prod : ∀ r s x y, x ∈ V r → y ∈ V s → x * y ∈ V (r+s))

include prod in
theorem affineDiff (d : Matrix I J K) (a : I → J → U → K)
    (ha : ∀ i j t, a i j t ∈ V 0) (u v : U → K) (r : ℤ)
    (h : ∀ t, v t - u t ∈ V r) (i : I) (j : J) :
    (affine d a v - affine d a u) i j ∈ V r := by
  simp only [Matrix.sub_apply, affine, Matrix.of_apply, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  apply (V r).sum_mem
  intro t _
  rw [← mul_sub]
  simpa only [zero_add] using prod 0 r _ _ (ha i j t) (h t)

include prod in
theorem stability (d : Matrix I J K) (a : I → J → U → K)
    (e : Matrix L I K) (b : L → I → U → K)
    (P : Matrix J I K) (Q : Matrix I L K) (u v : U → K) (s : ℤ)
    (ha : ∀ i j t, a i j t ∈ V 0) (hb : ∀ i j t, b i j t ∈ V 0)
    (hp : ∀ i j, P i j ∈ V (-s)) (hq : ∀ i j, Q i j ∈ V (-s)) :
    (∀ k : ℤ, (∀ t, v t - u t ∈ V (k+s)) → ∀ i j,
      (err d a e b P Q v - err d a e b P Q u) i j ∈ V k) ∧
    ((∀ t, v t - u t ∈ V (5*s)) →
      (∀ i j, err d a e b P Q u i j ∈ V (4*s)) →
      ∀ i j, err d a e b P Q v i j ∈ V (4*s)) := by
  classical
  suffices H : ∀ k : ℤ, (∀ t, v t - u t ∈ V (k+s)) → ∀ i j,
      (err d a e b P Q v - err d a e b P Q u) i j ∈ V k by
    refine ⟨H, ?_⟩
    intro hv hu i j
    have h := H (4*s) (by rw [show 4*s+s = 5*s by ring]; exact hv) i j
    simpa only [Matrix.sub_apply, sub_add_cancel] using (V (4*s)).add_mem h (hu i j)
  intro k h i j
  have eq : err d a e b P Q v - err d a e b P Q u =
      (affine d a v - affine d a u) * P + Q * (affine e b v - affine e b u) := by
    unfold err
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [eq, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  apply (V k).add_mem
  · apply (V k).sum_mem
    intro t _
    have z := prod (k+s) (-s) _ _ (affineDiff V prod d a ha u v _ h i t) (hp t j)
    rwa [show k+s + -s = k by ring] at z
  · apply (V k).sum_mem
    intro t _
    have z := prod (-s) (k+s) _ _ (hq i t) (affineDiff V prod e b hb u v _ h t j)
    rwa [show -s + (k+s) = k by ring] at z

end Q473.CE74.FixedPQ
