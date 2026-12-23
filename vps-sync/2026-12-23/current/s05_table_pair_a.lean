import Mathlib

namespace Q473Plus.Table1506A

noncomputable def entries (r : ℝ) : Finset ℤ := Finset.Icc (-⌊r⌋) ⌊r⌋

private theorem entry {r : ℝ} {z : ℤ} (h : |(z : ℝ)| ≤ r) :
    z ∈ entries r := by
  have hz : |z| ≤ ⌊r⌋ := Int.le_floor.mpr (by simpa using h)
  exact Finset.mem_Icc.mpr (abs_le.mp hz)

theorem bounds {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} (v : ι → V) (mul : V → V → V)
    (submul : ∀ i j, ‖mul (v i) (v j)‖ ≤ ‖v i‖ * ‖v j‖)
    (B : ℝ) (short : ∀ i, ‖v i‖ ≤ B)
    (G : ι → ι → ℤ) (T : ι → ι → ι → ℤ)
    (gram : ∀ i j, (G i j : ℝ) = inner ℝ (v i) (v j))
    (triple : ∀ i j k, (T i j k : ℝ) = inner ℝ (mul (v i) (v j)) (v k)) :
    (∀ i j, G i j ∈ entries (B^2)) ∧
    (∀ i j k, T i j k ∈ entries (B^3)) := by
  have pair (i j : ι) : ‖v i‖ * ‖v j‖ ≤ B^2 := by
    rw [sq]
    exact mul_le_mul (short i) (short j) (norm_nonneg _) ((norm_nonneg _).trans (short i))
  constructor
  · intro i j
    apply entry
    rw [gram]
    exact (abs_real_inner_le_norm _ _).trans (pair i j)
  · intro i j k
    apply entry
    rw [triple, pow_succ B 2]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul ((submul i j).trans (pair i j)) (short k) (norm_nonneg _) (sq_nonneg B))

end Q473Plus.Table1506A
