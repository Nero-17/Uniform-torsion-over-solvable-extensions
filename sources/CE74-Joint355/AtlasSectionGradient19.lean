import AtlasSectionTangent19
import AtlasSectionTestList19
import AtlasSectionDerivativeDual19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential MvPolynomial
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K L Ω R : Type} [Field K] [Field L] [Field Ω] [CommRing R]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra L R] [IsAlgClosed Ω] {b c m : ℕ}

def partial19 (j : Fin b) (p : Formula K (Fin b ⊕ Fin c)) :=
  tangentFormula19 (fun i => .coeff (if i=j then 1 else 0)) p

theorem gradient19 (y : Fin c → L) (x : Fin b → R)
    (p : Formula K (Fin b ⊕ Fin c)) :
    D L R (chartExpression x (specializeGraphParameter y p)) =
      ∑ j, chartExpression x (specializeGraphParameter y (partial19 j p)) • D L R (x j) := by
  unfold partial19
  induction p with
  | coeff a => simp [tangentFormula19,specializeGraphParameter,chartExpression]
  | var i =>
    cases i with
    | inl i =>
      have e (j : Fin b) :
          algebraMap L R (algebraMap K L (if i=j then 1 else 0)) =
            if i=j then 1 else 0 := by by_cases h : i=j <;> simp [h]
      simp only [tangentFormula19,specializeGraphParameter,chartExpression,e]
      simp [ite_smul]
    | inr i => simp [tangentFormula19,specializeGraphParameter,chartExpression]
  | add p q hp hq =>
    simp only [tangentFormula19,specializeGraphParameter,chartExpression,map_add,hp,hq,
      add_smul,Finset.sum_add_distrib]
  | sub p q hp hq =>
    simp only [tangentFormula19,specializeGraphParameter,chartExpression,map_sub,hp,hq,
      sub_smul,Finset.sum_sub_distrib]
  | mul p q hp hq =>
    simp only [tangentFormula19,specializeGraphParameter,chartExpression,Derivation.leibniz,
      hp,hq,add_smul,Finset.sum_add_distrib,Finset.smul_sum,← mul_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
#print axioms gradient19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
