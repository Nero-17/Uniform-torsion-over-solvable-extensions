import Q473.Polar.Realization
import Q473.Polar.Transport

/-! Pass from a polarized isomorphism on homology to the induced action
on columns of four endomorphisms. -/

namespace Q473.PolarBridge

open Matrix Q473.Polar

variable {ι κ μ : Type*}

def rowPair (A B : Matrix ι κ ℝ) : Matrix (ι ⊕ ι) κ ℝ :=
  Matrix.of (Sum.elim (fun i => A i) (fun i => B i))

theorem rowPair_gram [Fintype ι] (A B : Matrix ι κ ℝ) :
    (rowPair A B)ᵀ * rowPair A B = Aᵀ * A + Bᵀ * B := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Fintype.sum_sum_type, rowPair, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]

theorem fromBlocks_rowPair [Fintype ι] (A B C D : Matrix ι ι ℝ) (X Y : Matrix ι κ ℝ) :
    fromBlocks A B C D * rowPair X Y =
      rowPair (A * X + B * Y) (C * X + D * Y) := by
  ext i j
  cases i <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, rowPair, fromBlocks]

abbrev FourRows (ι : Type*) := (ι ⊕ ι) ⊕ (ι ⊕ ι)

/-- The two pairs have coordinates (0,1) and (2,3), respectively. -/
def endColumn {V : Type*} (ρ : V → Matrix ι ι ℝ) (x : Fin 4 → V) :
    Matrix (FourRows ι) ι ℝ :=
  rowPair (rowPair (ρ (x 0)) (ρ (x 1))) (rowPair (ρ (x 2)) (ρ (x 3)))

variable [Fintype ι] [Fintype κ]

theorem endColumn_trace {V : Type*} [NormedAddCommGroup V] (ρ : V → Matrix ι ι ℝ)
    (hρ : ∀ v, trace ((ρ v)ᵀ * ρ v) = ‖v‖ ^ 2) (x : Fin 4 → V) :
    trace ((endColumn ρ x)ᵀ * endColumn ρ x) = ∑ k, ‖x k‖ ^ 2 := by
  simp only [endColumn, rowPair_gram, trace_add, hρ]
  simp [Fin.sum_univ_succ, add_assoc]

/-- Equality of the pulled back bilinear forms survives right composition
by arbitrary rectangular matrices. -/
theorem homology_gram (T U F : Matrix ι ι ℝ)
    (h : Fᵀ * (Uᵀ * U) * F = Tᵀ * T) (X : Matrix ι κ ℝ) (Y : Matrix ι μ ℝ) :
    (U * (F * X))ᵀ * (U * (F * Y)) = (T * X)ᵀ * (T * Y) := by
  calc
    _ = Xᵀ * (Fᵀ * (Uᵀ * U) * F) * Y := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [h]; simp only [transpose_mul, Matrix.mul_assoc]

theorem homology_trace (T U F : Matrix ι ι ℝ)
    (h : Fᵀ * (Uᵀ * U) * F = Tᵀ * T) (X : Matrix ι κ ℝ) :
    trace ((U * (F * X))ᵀ * (U * (F * X))) = trace ((T * X)ᵀ * (T * X)) :=
  congrArg Matrix.trace (homology_gram T U F h X X)

variable {V : Type*} [NormedAddCommGroup V] [Module ℚ V]

/-- The three compatibility statements below are equalities of columns,
without metric hypotheses on the transformations. -/
theorem endColumn_isometry (ρ : V → Matrix ι ι ℝ)
    (hρ : ∀ v, trace ((ρ v)ᵀ * ρ v) = ‖v‖ ^ 2)
    (T U F : Matrix (FourRows ι) (FourRows ι) ℝ)
    (h : Fᵀ * (Uᵀ * U) * F = Tᵀ * T)
    (s t f : (Fin 4 → V) ≃ₗ[ℚ] (Fin 4 → V))
    (hs : ∀ x, endColumn ρ (s x) = T * endColumn ρ x)
    (ht : ∀ x, endColumn ρ (t x) = U * endColumn ρ x)
    (hf : ∀ x, endColumn ρ (f x) = F * endColumn ρ x)
    (x : Fin 4 → V) :
    ∑ k, ‖t (f x) k‖ ^ 2 = ∑ k, ‖s x k‖ ^ 2 := by
  rw [← endColumn_trace ρ hρ, ← endColumn_trace ρ hρ, ht, hf, hs]
  exact homology_trace T U F h _

theorem endColumn_transported_isometry (ρ : V → Matrix ι ι ℝ)
    (hρ : ∀ v, trace ((ρ v)ᵀ * ρ v) = ‖v‖ ^ 2)
    (T U F : Matrix (FourRows ι) (FourRows ι) ℝ)
    (h : Fᵀ * (Uᵀ * U) * F = Tᵀ * T)
    (s t f : (Fin 4 → V) ≃ₗ[ℚ] (Fin 4 → V))
    (hs : ∀ x, endColumn ρ (s x) = T * endColumn ρ x)
    (ht : ∀ x, endColumn ρ (t x) = U * endColumn ρ x)
    (hf : ∀ x, endColumn ρ (f x) = F * endColumn ρ x)
    (x : Fin 4 → V) :
    ∑ k, ‖transportedIsom s t f x k‖ ^ 2 = ∑ k, ‖x k‖ ^ 2 :=
  transportedIsom_isometry s t f (fun y => ∑ k, ‖y k‖ ^ 2)
    (endColumn_isometry ρ hρ T U F h s t f hs ht hf) x

end Q473.PolarBridge
