import Q473Plus.Effect.FourEnergy
open scoped Matrix.Norms.Frobenius
namespace Q473Plus.Effect.Coleman
open Matrix
theorem real_frobenius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖^2 = (Aᴴ * A).trace := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two,Real.norm_eq_abs,abs_mul_abs_self,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,pow_two]
  rw [Finset.sum_comm]
variable {R : Type} [Ring R] [StarRing R] [Algebra ℚ R] {m : ℕ}
def homologyTrace (f : R →ₐ[ℚ] Matrix (Fin (2*m)) (Fin (2*m)) ℝ) : R →+ ℝ where
  toFun x := (f x).trace
  map_zero' := by simp
  map_add' := by intros; simp

theorem homology_metric (f : R →ₐ[ℚ] Matrix (Fin (2*m)) (Fin (2*m)) ℝ)
    (inj : Function.Injective f) (adj : ∀ x, f (star x) = (f x)ᴴ) :
    letI := NormedRing.induced R _ f inj
    letI : NormedSpace ℚ R := NormedSpace.induced ℚ R _ f
    (∀ x, homologyTrace f (star x) = homologyTrace f x) ∧
    (∀ x, ‖x‖^2 = homologyTrace f (star x * x)) ∧
    homologyTrace f 1 = 2*(m : ℝ) := by
  letI := NormedRing.induced R _ f inj
  letI : NormedSpace ℚ R := NormedSpace.induced ℚ R _ f
  refine ⟨?_,?_,?_⟩
  · intro x
    change (f (star x)).trace = (f x).trace
    rw [adj,trace_conjTranspose,star_trivial]
  · intro x
    change ‖f x‖^2 = (f (star x * x)).trace
    rw [map_mul,adj,real_frobenius]
  · change (f 1).trace = _
    simp
end Q473Plus.Effect.Coleman
