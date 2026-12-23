import s06_17671_swap_basechange
import s09_2267_actual_image

namespace Q473.CE74.TateSquare2342
open scoped TensorProduct
open Polynomial Q473.CE74.Swap17671
noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {p : ℕ} [Fact p.Prime]

abbrev V (p : ℕ) [Fact p.Prime] (J : Type*) := ℚ_[p] ⊗[ℚ] (J → ℚ)
abbrev b (p : ℕ) [Fact p.Prime] (J : Type*) [Fintype J] [DecidableEq J] :=
  (Pi.basisFun ℚ J).baseChange ℚ_[p]
abbrev C (p : ℕ) [Fact p.Prime] (J : Type*) [Fintype J] [DecidableEq J] :=
  (b p J).equivFun

def e (M : I → Matrix J J ℤ) (i : I) : Module.End ℚ (J → ℚ) :=
  Matrix.toLinAlgEquiv' ((M i).map (Int.cast : ℤ → ℚ))

def eP (U : I → Matrix J J ℤ_[p]) (i : I) : Module.End ℚ_[p] (J → ℚ_[p]) :=
  Matrix.toLinAlgEquiv' ((U i).map (algebraMap ℤ_[p] ℚ_[p]))

def d (M : I → Matrix J J ℤ) (c : I → I → ℚ) (i : I) :=
  ∑ j, c i j • e M j

def dP (U : I → Matrix J J ℤ_[p]) (c : I → I → ℚ) (i : I) :=
  ∑ j, algebraMap ℚ ℚ_[p] (c i j) • eP U j

theorem matrix_conj (T : Module.End ℚ_[p] (V p J)) :
    LinearMap.toMatrix (Pi.basisFun ℚ_[p] J) (Pi.basisFun ℚ_[p] J)
      ((C p J).conjAlgEquiv ℚ_[p] T) = LinearMap.toMatrix (b p J) (b p J) T := by
  ext i j
  have h : (C p J).symm (Pi.basisFun ℚ_[p] J j) = b p J j := by
    apply (C p J).injective
    rw [LinearEquiv.apply_symm_apply]
    funext k
    unfold C
    rw [Module.Basis.equivFun_self, Pi.basisFun_apply]
    simp [Pi.single_apply, eq_comm]
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    LinearEquiv.conjAlgEquiv_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h, Pi.basisFun_repr]
  rfl

variable (M : I → Matrix J J ℤ) (U : I → Matrix J J ℤ_[p])
    (hu : ∀ i, U i = (M i).map (Int.cast : ℤ → ℤ_[p])) (c : I → I → ℚ)

include hu in
theorem conj_e (i : I) :
    (C p J).conjAlgEquiv ℚ_[p] ((e M i).baseChange ℚ_[p]) = eP U i := by
  apply (LinearMap.toMatrixAlgEquiv (Pi.basisFun ℚ_[p] J)).injective
  change LinearMap.toMatrix (Pi.basisFun ℚ_[p] J) (Pi.basisFun ℚ_[p] J) _ =
    LinearMap.toMatrix (Pi.basisFun ℚ_[p] J) (Pi.basisFun ℚ_[p] J) _
  rw [matrix_conj]
  have ht : LinearMap.toMatrix (Pi.basisFun ℚ_[p] J) (Pi.basisFun ℚ_[p] J) (eP U i) =
      (U i).map (algebraMap ℤ_[p] ℚ_[p]) := by
    ext a j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    exact congrFun (Matrix.mulVec_single_one _ j) a
  rw [ht, hu]
  ext a j
  exact (ActualImage2267.entries (L := ℚ_[p]) ((M i).map (Int.cast : ℤ → ℚ)) a j).trans
    (by simp)

include hu in
theorem conj_d (i : I) :
    (C p J).conjAlgEquiv ℚ_[p] ((d M c i).baseChange ℚ_[p]) = dP U c i := by
  change (C p J).conjAlgEquiv ℚ_[p]
    (Module.End.baseChangeHom ℚ ℚ_[p] (J → ℚ) (d M c i)) = _
  unfold d dP
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, ← IsScalarTower.algebraMap_smul ℚ_[p] (c i j), map_smul]
  exact congrArg (fun t => algebraMap ℚ ℚ_[p] (c i j) • t) (conj_e M U hu j)

include hu in
theorem dual_local (dual : ∀ i j, LinearMap.trace ℚ (J → ℚ) (e M i * d M c j) =
    if i = j then 1 else 0) (i j : I) :
    LinearMap.trace ℚ_[p] (J → ℚ_[p]) (eP U i * dP U c j) =
      if i = j then 1 else 0 := by
  rw [← conj_e M U hu, ← conj_d M U hu c, ← map_mul, ← LinearMap.baseChange_mul,
    LinearMap.trace_eq_matrix_trace ℚ_[p] (Pi.basisFun ℚ_[p] J), matrix_conj,
    ← LinearMap.trace_eq_matrix_trace ℚ_[p] (b p J), LinearMap.trace_baseChange, dual]
  split <;> simp

abbrev square (p : ℕ) [Fact p.Prime] (J : Type*) [Fintype J] [DecidableEq J] :=
  TensorProduct.congr (C p J) (C p J)

include hu in
theorem square_conj :
    (square p J).conjAlgEquiv ℚ_[p] (SL ℚ_[p] (e M) (d M c)) = S (eP U) (dP U c) := by
  have he (i : I) (x : V p J) :
      C p J ((e M i).baseChange ℚ_[p] x) = eP U i (C p J x) := by
    rw [← conj_e M U hu, LinearEquiv.conjAlgEquiv_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have hd (i : I) (x : V p J) :
      C p J ((d M c i).baseChange ℚ_[p] x) = dP U c i (C p J x) := by
    rw [← conj_d M U hu c, LinearEquiv.conjAlgEquiv_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  apply LinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := (square p J).surjective y
  rw [LinearEquiv.conjAlgEquiv_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [SL, S, LinearMap.sum_apply, TensorProduct.map_tmul,
      map_sum, square, TensorProduct.congr_tmul, he, hd]

include hu in
theorem local_annihilator (g : ℕ) (h : aeval (S (e M) (d M c)) (F ℚ g) = 0) :
    aeval (S (eP U) (dP U c)) (F ℚ_[p] g) = 0 := by
  rw [← square_conj M U hu c, aeval_algHom_apply,
    Swap17671.annihilator ℚ_[p] (e M) (d M c) g h, map_zero]

end
end Q473.CE74.TateSquare2342
