import Q473Plus.Effect.DetFormula
import Q473Plus.Effect.QuotNumerator
import Q473Plus.Effect.FieldFractionTest
import Q473Plus.Effect.CrossChart
namespace Q473Plus.Effect.Payload
open Atlas Module KaehlerDifferential
variable {K F : Type} [Field K] [Field F] [Algebra K F] {n m : ℕ}

def changeFraction (P : Matrix (Fin n) (Fin n) (Formula K (Fin n))) (σ : Fin m → Fin n)
    (p q : Fin m → Formula K (Fin n)) : FractionPair K n :=
  (detFormula (Matrix.of fun i j => sumFormula (List.ofFn fun k =>
    .mul (quotNumerator k (p j) (q j)) (P (σ i) k))),
   detFormula (Matrix.of fun i j =>
    .mul (.mul (q j) (q j)) (P (σ i) (σ j))))

private theorem eval_sum_terms (x : Fin n → F) (l : List (Formula K (Fin n))) :
    chartExpression x (sumFormula l) = (l.map (chartExpression x)).sum := by
  induction l <;> simp_all [sumFormula,chartExpression]

theorem changeFraction_correct [FiniteDimensional F (KaehlerDifferential K F)]
    (dim : finrank F (KaehlerDifferential K F) = m)
    (A B : CrossChart K F m) (P : Matrix (Fin A.n) (Fin A.n) (Formula K (Fin A.n)))
    (hP : ∀ i j, chartExpression A.x (P i j) = A.P i j)
    (p q : Fin m → Formula K (Fin A.n))
    (rep : ∀ j, representsFraction A.x (p j,q j) (B.samples j)) :
    representsFraction A.x (changeFraction P A.σ p q) ((A.basis dim).det (B.basis dim)) := by
  let v := fun j => chartExpression A.x (q j) ^ 2
  have nz : (∏ j, v j) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun j _ => pow_ne_zero _ (rep j).1)
  let a := fun j k => chartQuotPartial A.x k (p j) (q j)
  let N := Matrix.of fun i j => ∑ k, a j k * A.P (A.σ i) k
  let D := Matrix.of fun i j => A.P (A.σ i) (A.σ j)
  have num : chartExpression A.x (changeFraction P A.σ p q).1 = (∏ j, v j) * N.det := by
    simp only [changeFraction,detFormula_eval,← Matrix.det_mul_row]
    congr 1
    ext i j
    simp only [Matrix.map_apply,Matrix.of_apply,eval_sum_terms,List.map_ofFn,List.sum_ofFn,
      Function.comp_apply,chartExpression,hP,quotNumerator_eval _ _ _ _ (rep j).1,N,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [a,v]
    ring
  have den : chartExpression A.x (changeFraction P A.σ p q).2 = (∏ j, v j) * D.det := by
    simp only [changeFraction,detFormula_eval,← Matrix.det_mul_row]
    congr 1
    ext i j
    simp only [Matrix.map_apply,Matrix.of_apply,chartExpression,hP,D,v,sq]
  refine ⟨den.symm ▸ mul_ne_zero nz A.nz,?_⟩
  rw [num,den,mul_div_mul_left _ _ nz,← A.change_correct B dim p q (fun j => (rep j).2)]
  rfl

end Q473Plus.Effect.Payload
