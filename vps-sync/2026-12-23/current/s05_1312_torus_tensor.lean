import s05_1312_torus_restrict
import s05_1312_real_matrix

namespace Q473.CE74.Torus1312
open Module TensorProduct
noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : AddSubgroup V) (b : Basis ι ℤ L) (d : Basis ι ℝ V)

def tensorEquiv : (ℝ ⊗[ℤ] L) ≃ₗ[ℝ] V :=
  (b.baseChange ℝ).equiv d (Equiv.refl ι)

variable (hd : ∀ i, d i = (b i : V))
include hd

theorem tensorEquiv_pure (r : ℝ) (x : L) :
    tensorEquiv L b d (r ⊗ₜ[ℤ] x) = r • (x : V) := by
  let j : L →ₗ[ℤ] V :=
    { toFun := fun y => y.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : (tensorEquiv L b d).toLinearMap = j.liftBaseChange ℝ := by
    apply (b.baseChange ℝ).ext
    intro i
    change (b.baseChange ℝ).equiv d (Equiv.refl ι) (b.baseChange ℝ i) = _
    rw [Basis.equiv_apply, Basis.baseChange_apply, LinearMap.liftBaseChange_tmul, one_smul]
    exact hd i
  change (tensorEquiv L b d).toLinearMap (r ⊗ₜ[ℤ] x) = _
  rw [he, LinearMap.liftBaseChange_tmul] <;> rfl

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem tensor_intertwines (f : liftable L) (z : ℝ ⊗[ℤ] L) :
    tensorEquiv L b d ((restriction L f).baseChange ℝ z) =
      chosen L f (tensorEquiv L b d z) := by
  have e : (tensorEquiv L b d).toLinearMap.comp ((restriction L f).baseChange ℝ) =
      (chosen L f).comp (tensorEquiv L b d).toLinearMap := by
    apply (b.baseChange ℝ).ext
    intro i
    rw [Basis.baseChange_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.baseChange_tmul]
    change tensorEquiv L b d ((1 : ℝ) ⊗ₜ[ℤ] (restriction L f (b i))) =
      chosen L f (tensorEquiv L b d ((1 : ℝ) ⊗ₜ[ℤ] b i))
    simp only [tensorEquiv_pure L b d hd, one_smul] <;> rfl
  exact LinearMap.congr_fun e z

theorem tensor_matrix [Fintype ι] [DecidableEq ι] (c : Basis ι ℝ V) :
    ∃ P Q : Matrix ι ι ℝ, P * Q = 1 ∧ Q * P = 1 ∧
      ∀ f : liftable L, LinearMap.toMatrix c c (chosen L f) =
        P * (LinearMap.toMatrix b b (restriction L f)).map (Int.cast : ℤ → ℝ) * Q := by
  let e := tensorEquiv L b d
  obtain ⟨P, Q, hPQ, hQP, h⟩ := s05_1312_real_matrix b (c.map e.symm)
  refine ⟨P, Q, hPQ, hQP, fun f => ?_⟩
  rw [← h (restriction L f)]
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  change c.repr (chosen L f (c j)) i =
    c.repr (e ((restriction L f).baseChange ℝ (e.symm (c j)))) i
  have he : e ((restriction L f).baseChange ℝ (e.symm (c j))) =
      chosen L f (e (e.symm (c j))) := tensor_intertwines L b d hd f _
  rw [he, e.apply_symm_apply]

end
end Q473.CE74.Torus1312
