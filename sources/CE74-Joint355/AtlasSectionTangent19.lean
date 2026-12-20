import AtlasSectionTangentLift19
import Mathlib.Algebra.TrivSqZeroExt.Basic
import AtlasSectionTestList19
import AtlasSectionDerivativeDual19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential MvPolynomial
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K L Ω R : Type} [Field K] [Field L] [Field Ω] [CommRing R]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra L R] [IsAlgClosed Ω] {b c m : ℕ}

def tangentFormula19 (V : Fin b → Formula K (Fin b ⊕ Fin c)) :
    Formula K (Fin b ⊕ Fin c) → Formula K (Fin b ⊕ Fin c)
  | .coeff _ => .coeff 0
  | .var (.inl i) => V i
  | .var (.inr _) => .coeff 0
  | .sub p q => .sub (tangentFormula19 V p) (tangentFormula19 V q)
  | .add p q => .add (tangentFormula19 V p) (tangentFormula19 V q)
  | .mul p q => .add (.mul p (tangentFormula19 V q)) (.mul (tangentFormula19 V p) q)

theorem tangent_eval19 (y : Fin c → L) (x : Fin b → R)
    (V : Fin b → Formula K (Fin b ⊕ Fin c)) (p : Formula K (Fin b ⊕ Fin c)) :
    let ev := fun q => chartExpression x (specializeGraphParameter y q)
    let w : Fin b → TrivSqZeroExt R R := fun i => ⟨x i,ev (V i)⟩
    (chartExpression w (specializeGraphParameter y p)).fst = ev p ∧
      (chartExpression w (specializeGraphParameter y p)).snd = ev (tangentFormula19 V p) := by
  intro ev w
  induction p with
  | coeff a => exact ⟨rfl,by simp [ev,tangentFormula19,specializeGraphParameter,chartExpression];rfl⟩
  | var i =>
    cases i with
    | inl i => exact ⟨rfl,rfl⟩
    | inr i => exact ⟨rfl,by simp [ev,tangentFormula19,specializeGraphParameter,chartExpression];rfl⟩
  | add p q hp hq | sub p q hp hq | mul p q hp hq =>
    simp only [tangentFormula19,specializeGraphParameter,chartExpression,ev] at *
    simp [hp.1,hp.2,hq.1,hq.2,smul_eq_mul,mul_comm]
#print axioms tangent_eval19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
