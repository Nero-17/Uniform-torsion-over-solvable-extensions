import Q473Plus.Effect.TensorRelations
import Q473Plus.Effect.QueryRecode
namespace Q473Plus.Effect.Payload
open Atlas
open scoped TensorProduct
variable {K R L : Type} [Field K] [CommRing R] [Algebra K R] [Field L] [Algebra K L] {n m : ℕ}
attribute [local instance] Algebra.TensorProduct.rightAlgebra

def tensorFormula (y : Fin m → L) (f : Formula K (Fin (n+m))) : Formula L (Fin n) :=
  f.recode (Formula.coeff ∘ algebraMap K L)
    (Fin.append Formula.var (fun j => Formula.coeff (y j)))

theorem tensorFormula_eval (x : Fin n → R) (y : Fin m → L) (f : Formula K (Fin (n+m))) :
    chartExpression (fun i => x i ⊗ₜ[K] (1:L)) (tensorFormula y f) =
      chartExpression (tensorGenerators (K := K) x y) f := by
  unfold tensorFormula
  induction f with
  | var i =>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [Formula.recode,Fin.append_left,tensorGenerators,chartExpression]
    · simp [Formula.recode,Fin.append_right,tensorGenerators,chartExpression,
        Algebra.TensorProduct.right_algebraMap_apply]
  | coeff a => exact (IsScalarTower.algebraMap_apply K L (R ⊗[K] L) a).symm
  | _ => simp_all [Formula.recode,chartExpression]
end Q473Plus.Effect.Payload
