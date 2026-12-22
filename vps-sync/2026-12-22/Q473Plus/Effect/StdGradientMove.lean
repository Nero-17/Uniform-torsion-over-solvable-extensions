import Q473Plus.Effect.StdGradient
import Q473Plus.Effect.ConeDegree

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {Ω : Type} [Field Ω] {r : ℕ}

noncomputable def gradientChangeMap (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) :
    (Fin 1 × Fin r → Ω) →ₗ[Ω] (Fin 1 × Fin r → Ω) where
  toFun v := ∑ i : Fin 1 × Fin r, v i • gradient 0 (framePull 1 f (X i))
  map_add' u v := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum,mul_smul]

private theorem gradient_X_one (z : Fin 1 × Fin r → Ω) (i : Fin 1 × Fin r) :
    gradient z (X i) = Pi.single i 1 := by
  ext j
  simp [gradient,pderiv_X,Pi.single_apply,eq_comm]

private theorem gradient_change_X (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (z : Fin 1 × Fin r → Ω) (i : Fin 1 × Fin r) :
    gradient z (framePull 1 f (X i)) =
      gradientChangeMap f (gradient (Function.uncurry (inFrame f z)) (X i)) := by
  rw [gradient_X_one]
  have e : gradientChangeMap f (Pi.single i 1) = gradient 0 (framePull 1 f (X i)) := by
    simp [gradientChangeMap,Pi.single_apply,ite_smul]
  rw [e]
  ext j
  simp [gradient,framePull,Derivation.leibniz,pderiv_X,Pi.single_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i' _ => ?_
  split <;> simp

private theorem gradient_mul_one (z : Fin 1 × Fin r → Ω)
    (p q : MvPolynomial (Fin 1 × Fin r) Ω) :
    gradient z (p*q) = aeval z p • gradient z q + aeval z q • gradient z p := by
  ext j
  simp only [gradient,Derivation.leibniz,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]

variable [IsAlgClosed Ω]

theorem gradient_framePull_map (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (z : Fin 1 × Fin r → Ω) (p : MvPolynomial (Fin 1 × Fin r) Ω) :
    gradient z (framePull 1 f p) =
      gradientChangeMap f (gradient (Function.uncurry (inFrame f z)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h (v : Fin 1 × Fin r → Ω) : gradient v (C a) = 0 := by
      ext j
      simp [gradient]
    simp [framePull,h]
  | add p q hp hq =>
    have h (v : Fin 1 × Fin r → Ω) (a b : MvPolynomial (Fin 1 × Fin r) Ω) :
        gradient v (a+b) = gradient v a + gradient v b := by
      ext j
      simp [gradient]
    rw [map_add,h,h,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,gradient_mul_one,gradient_mul_one,map_add,map_smul,map_smul,
      framePull_eval,framePull_eval,hp,gradient_change_X]

private theorem gradientChange_inverse (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) :
    Function.LeftInverse (gradientChangeMap f.symm) (gradientChangeMap f) := by
  have h (i : Fin 1 × Fin r) :
      gradientChangeMap f.symm (gradientChangeMap f (Pi.single i 1)) = Pi.single i 1 := by
    have e := gradient_framePull_map f.symm 0 (framePull 1 f (X i))
    rw [framePull_inverse,gradient_X_one,gradient_framePull_map,gradient_X_one] at e
    exact e.symm
  intro v
  have d : ∑ i, v i • (Pi.single i 1 : Fin 1 × Fin r → Ω) = v := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← d]
  simp only [map_sum,map_smul,h]
  exact d

noncomputable def gradientChange (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) :
    (Fin 1 × Fin r → Ω) ≃ₗ[Ω] (Fin 1 × Fin r → Ω) :=
  { gradientChangeMap f with
    invFun := gradientChangeMap f.symm
    left_inv := gradientChange_inverse f
    right_inv := gradientChange_inverse f.symm }

theorem gradient_framePull (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (z : Fin 1 × Fin r → Ω) (p : MvPolynomial (Fin 1 × Fin r) Ω) :
    gradient z (framePull 1 f p) =
      gradientChange f (gradient (Function.uncurry (inFrame f z)) p) :=
  gradient_framePull_map f z p

end Q473Plus.Effect.Atlas.Query


