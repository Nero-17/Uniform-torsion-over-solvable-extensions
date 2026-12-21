import ImageDepth53

namespace Q473Plus.Lie.Grid.Model
variable {p d : ℕ} [Fact p.Prime]
local notation "M" => Matrix (Fin d) (Fin d) ℤ_[p]

theorem bracket_span_le73 (L K : Set M)
    (inc : Submodule.span ℤ_[p] L ≤ Submodule.span ℤ_[p] K) :
    matrixBracketSpan52 L ≤ matrixBracketSpan52 K := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,b,hb,rfl⟩
  have left := inc (Submodule.subset_span ha)
  have right := inc (Submodule.subset_span hb)
  clear ha hb
  induction left using Submodule.span_induction with
  | mem a ha =>
    induction right using Submodule.span_induction with
    | mem b hb => exact Submodule.subset_span ⟨a,ha,b,hb,rfl⟩
    | zero => simp
    | add u v _ _ hu hv =>
      rw [mul_add, add_mul, add_sub_add_comm]
      exact (matrixBracketSpan52 K).add_mem hu hv
    | smul c u _ hu =>
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
      exact (matrixBracketSpan52 K).smul_mem c hu
  | zero => simp
  | add u v _ _ hu hv =>
    rw [add_mul, mul_add, add_sub_add_comm]
    exact (matrixBracketSpan52 K).add_mem hu hv
  | smul c u _ hu =>
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
    exact (matrixBracketSpan52 K).smul_mem c hu

theorem matrix_bracket_span_eq73 (L K : Set M)
    (eq : Submodule.span ℤ_[p] L = Submodule.span ℤ_[p] K) :
    matrixBracketSpan52 L = matrixBracketSpan52 K :=
  le_antisymm (bracket_span_le73 L K eq.le) (bracket_span_le73 K L eq.ge)

theorem bracket_span_eq73 (L K : Set M)
    (eq : Submodule.span ℤ_[p] L = Submodule.span ℤ_[p] K) (h : ℕ) :
    Submodule.span ℤ_[p] (bracketWords24 L h) =
      Submodule.span ℤ_[p] (bracketWords24 K h) := by
  induction h with
  | zero => exact eq
  | succ h ih =>
    rw [← words_span53 L h, ← words_span53 K h]
    exact matrix_bracket_span_eq73 _ _ ih

end Q473Plus.Lie.Grid.Model
