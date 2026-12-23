import Mathlib

namespace Q473.Scale2856
open MvPolynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] {M : ℕ}

-- The two conjuncts are the unfolded ProjVariety.IsPoint predicate.
theorem scale_point (I : Ideal (MvPolynomial (Fin (M + 1)) k))
    (homogeneous : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I)
    (x : Fin (M + 1) → F) (hx : x ≠ 0 ∧ ∀ p ∈ I, aeval x p = 0)
    (c : F) (hc : c ≠ 0) :
    c • x ≠ 0 ∧ ∀ p ∈ I, aeval (c • x) p = 0 := by
  refine ⟨smul_ne_zero hc hx.1, ?_⟩
  intro p hp
  rw [← sum_homogeneousComponent p, map_sum]
  apply Finset.sum_eq_zero
  intro d _
  have hd : (homogeneousComponent d p).IsHomogeneous d := homogeneousComponent_mem d p
  have hz := hx.2 _ (homogeneous p hp d)
  change eval₂ (algebraMap k F) x (homogeneousComponent d p) = 0 at hz
  change eval₂ (algebraMap k F) (c • x) (homogeneousComponent d p) = 0
  rw [← eval_map] at hz
  rw [← eval_map, (hd.map (algebraMap k F)).eval_smul, hz, mul_zero]

theorem normalize_point (I : Ideal (MvPolynomial (Fin (M + 1)) k))
    (homogeneous : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I)
    (x : Fin (M + 1) → F) (hx : x ≠ 0 ∧ ∀ p ∈ I, aeval x p = 0)
    (i : Fin (M + 1)) (hi : x i ≠ 0) :
    let y := (x i)⁻¹ • x
    y i = 1 ∧ (y ≠ 0 ∧ ∀ p ∈ I, aeval y p = 0) := by
  refine ⟨?_, scale_point I homogeneous x hx _ (inv_ne_zero hi)⟩
  exact inv_mul_cancel₀ hi

end Q473.Scale2856
