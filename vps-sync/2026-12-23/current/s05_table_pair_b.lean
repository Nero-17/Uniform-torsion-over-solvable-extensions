import Mathlib
open Matrix
open scoped BigOperators
namespace Q473.CE74.Table1506
variable {ι A : Type*} [Fintype ι] [DecidableEq ι]

theorem solve (G : Matrix ι ι ℚ) (h : IsUnit G.det) (t : ι → ℚ) :
    ∃! v : ι → ℚ, G *ᵥ v = t := by
  refine ⟨G⁻¹ *ᵥ t, ?_, ?_⟩
  · change G *ᵥ (G⁻¹ *ᵥ t) = t
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G h, Matrix.one_mulVec]
  · intro v hv
    rw [← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G h, Matrix.one_mulVec]

variable [Ring A] [Algebra ℚ A] (b : Module.Basis ι ℚ A) (B : A →ₗ[ℚ] A →ₗ[ℚ] ℚ)

noncomputable def gram : Matrix ι ι ℚ := Matrix.of fun i j => B (b i) (b j)

noncomputable def triple (i j k : ι) := B (b k) (b i * b j)

noncomputable def table (G : Matrix ι ι ℚ) (T : ι → ι → ι → ℚ)
    (x y : ι → ℚ) : ι → ℚ :=
  ∑ i, ∑ j, x i • (y j • (G⁻¹ *ᵥ T i j))

theorem columns (h : IsUnit (gram b B).det) (i j : ι) :
    b.equivFun (b i * b j) = (gram b B)⁻¹ *ᵥ triple b B i j := by
  have he : gram b B *ᵥ b.equivFun (b i * b j) = triple b B i j := by
    funext k
    have e := congrArg (B (b k)) (b.sum_repr (b i * b j))
    rw [map_sum] at e
    simpa [mul_comm, Matrix.mulVec, dotProduct, gram, triple, map_sum, smul_eq_mul] using e
  rw [← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec]

theorem preserves_mul (h : IsUnit (gram b B).det) (x y : A) :
    b.equivFun (x * y) = table (gram b B) (triple b B) (b.equivFun x) (b.equivFun y) := by
  calc
    _ = b.equivFun ((∑ i, b.repr x i • b i) * (∑ j, b.repr y j • b j)) := by
      rw [b.sum_repr, b.sum_repr]
    _ = _ := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        map_sum, map_smul, columns b B h, table]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      exact smul_comm (b.repr y j) (b.repr x i) ((gram b B)⁻¹ *ᵥ triple b B i j)

#print axioms solve
#print axioms preserves_mul
end Q473.CE74.Table1506
