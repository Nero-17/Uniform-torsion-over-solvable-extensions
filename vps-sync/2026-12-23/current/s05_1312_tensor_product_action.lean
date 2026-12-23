import s05_1312_tensor_faithful
import s05_1312_torus_tensor
import s05_norm_pair_b

namespace Q473.CE74.Torus1312
open scoped TensorProduct
open Q473.CE74.Norm1312
noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L : AddSubgroup V) [DiscreteTopology L]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ L)
    (d c : Module.Basis ι ℝ V)

theorem tensor_product_action (hd : ∀ i, d i = (b i : V))
    (span : Submodule.span ℝ (L : Set V) = ⊤) :
    ∃ (P Q : Matrix ι ι ℝ) (A : (ℝ ⊗[ℤ] (liftable L)) →ₐ[ℝ] Matrix ι ι ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧
      (∀ x, A x = P * realMatrixTensor L b x * Q) ∧
      Function.Injective A ∧
      (∀ (r : ℝ) (f : liftable L), A (r ⊗ₜ[ℤ] f) =
        r • LinearMap.toMatrix c c (chosen L f)) ∧
      ∀ x y, energy (A (x * y)) ≤ energy (A x) * energy (A y) := by
  obtain ⟨P, Q, hp, hq, hc⟩ := tensor_matrix L b d hd c
  let T : (ℝ ⊗[ℤ] (liftable L)) →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun x => P * realMatrixTensor L b x * Q
      map_add' := by intro x y; rw [map_add, mul_add, add_mul]
      map_smul' := by
        intro r x
        change P * realMatrixTensor L b (r • x) * Q =
          r • (P * realMatrixTensor L b x * Q)
        rw [map_smul, mul_smul_comm, smul_mul_assoc] }
  have pureT (r : ℝ) (f : liftable L) :
      T (r ⊗ₜ[ℤ] f) = r • LinearMap.toMatrix c c (chosen L f) := by
    change P * realMatrixTensor L b (r ⊗ₜ[ℤ] f) * Q = _
    rw [realMatrixTensor_tmul, mul_smul_comm, smul_mul_assoc, hc] <;> 
      simp only [algebraMap_int_eq] <;> rfl
  have h1 : T 1 = 1 := by
    rw [Algebra.TensorProduct.one_def, pureT, one_smul,
      chosen_eq L 1 LinearMap.id (fun _ => rfl), LinearMap.toMatrix_id]
  have hm (x y : ℝ ⊗[ℤ] (liftable L)) : T (x * y) = T x * T y := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => rw [add_mul, map_add, hx, hz, map_add, add_mul]
    | tmul r f =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, mul_add]
      | tmul s g =>
        have he : chosen L (f * g) = (chosen L f).comp (chosen L g) := by
          apply chosen_eq
          intro v
          rw [LinearMap.comp_apply, chosen_spec, chosen_spec] <;> rfl
        rw [Algebra.TensorProduct.tmul_mul_tmul, pureT, pureT, pureT, he,
          LinearMap.toMatrix_comp c c c, smul_mul_assoc, mul_smul_comm, mul_smul]
  let A := AlgHom.ofLinearMap T h1 hm
  refine ⟨P, Q, A, hp, hq, fun _ => rfl, ?_, pureT, ?_⟩
  · intro x y h
    apply realMatrixTensor_injective L b span
    change P * realMatrixTensor L b x * Q = P * realMatrixTensor L b y * Q at h
    have cancel (M : Matrix ι ι ℝ) : Q * (P * M * Q) * P = M := by
      rw [← mul_assoc Q (P * M) Q, ← mul_assoc Q P M, hq, one_mul,
        mul_assoc, hq, mul_one]
    exact (cancel _).symm.trans ((congrArg (fun M => Q * M * P) h).trans (cancel _))
  · intro x y
    rw [map_mul]
    exact energy_mul _ _

end
end Q473.CE74.Torus1312
