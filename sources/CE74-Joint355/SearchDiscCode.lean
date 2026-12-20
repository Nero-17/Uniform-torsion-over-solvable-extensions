import Q473Plus.Effect.BasisTraceCode

namespace Q473Plus.Effect.FiniteProof
variable {L : Type} [Field L] [NumberField L] {r : ℕ}

def discCode (M : Fin r → Matrix (Fin r) (Fin r) ℤ) : ℚ :=
  let T := fun i => Matrix.of fun k j => (M i k j : ℚ)
  (Matrix.of fun i j => (T i * T j).trace).det

theorem discCode_eq (b : Module.Basis (Fin r) ℚ L)
    (M : Fin r → Matrix (Fin r) (Fin r) ℤ)
    (h : ∀ i j, ∑ k, M i k j • b k = b i * b j) :
    discCode M = Algebra.discr ℚ b := by
  have table (i : Fin r) : (Matrix.of fun k j => (M i k j : ℚ)) =
      Algebra.leftMulMatrix b (b i) := by
    ext k j
    have col : (fun a => (M i a j : ℚ)) = b.equivFun (b i * b j) := by
      apply b.equivFun.symm.injective
      rw [b.equivFun.symm_apply_apply, Module.Basis.equivFun_symm_apply]
      simpa only [Int.cast_smul_eq_zsmul] using h i j
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    exact congrFun col k
  rw [discCode, Algebra.discr_def]
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.of_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
    Algebra.trace_eq_matrix_trace b, map_mul]
  exact congrArg Matrix.trace (congrArg₂ (· * ·) (table i) (table j))

theorem discCode_power [DecidableEq L] (p : PowerBasis ℚ L)
    (hit : ∀ i j, ∃ n, traceColumnTest (fun k => p.basis k) i j n = true) :
    discCode (basisMatrixCode (fun k => p.basis k) hit) = Algebra.discr ℚ p.basis := by
  apply discCode_eq
  intro i j
  exact of_decide_eq_true (Nat.find_spec (hit i j))

#print axioms discCode_power
end Q473Plus.Effect.FiniteProof
