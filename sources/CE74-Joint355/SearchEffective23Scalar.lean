import SearchEffective23Field
import SearchEffective23Local

namespace Q473Plus.Effect.FiniteProof
open Atlas
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m n : ℕ}

def scalarEval (unit : Fin m → K) (table : Fin m → Fin m → Fin m → K)
    (x : Fin n → Fin m → K) : Formula K (Fin n) → Fin m → K
  | .coeff a => a • unit
  | .var i => x i
  | .sub p q => scalarEval unit table x p - scalarEval unit table x q
  | .add p q => scalarEval unit table x p + scalarEval unit table x q
  | .mul p q => multiplyCoordinates table (scalarEval unit table x p) (scalarEval unit table x q)

theorem scalarEval_decode (b : Module.Basis (Fin m) K L)
    (unit : Fin m → K) (table : Fin m → Fin m → Fin m → K)
    (hu : unit = b.equivFun 1) (ht : ∀ i j, table i j = b.equivFun (b i * b j))
    (x : Fin n → L) (p : Formula K (Fin n)) :
    b.equivFun.symm (scalarEval unit table (fun i => b.equivFun (x i)) p) =
      chartExpression x p := by
  induction p with
  | coeff a =>
    rw [scalarEval, chartExpression, map_smul, hu, LinearEquiv.symm_apply_apply,
      Algebra.smul_def, mul_one]
  | var i => exact b.equivFun.symm_apply_apply (x i)
  | sub p q hp hq => rw [scalarEval, chartExpression, map_sub, hp, hq]
  | add p q hp hq => rw [scalarEval, chartExpression, map_add, hp, hq]
  | mul p q hp hq =>
    rw [scalarEval, chartExpression, multiplyCoordinates_correct b table ht, hp, hq]

def scalarZeroTest [DecidableEq K] [Encodable K]
    (unit : Fin m → K) (table : Fin m → Fin m → Fin m → K)
    (x : Fin n → Fin m → K) (y : Fin m → K) (k : ℕ) : Bool :=
  decide (scalarEval unit table x (formulaAt k) - y = 0)

theorem scalarZeroTest_local [DecidableEq K] [Encodable K] [DecidableEq L]
    (b : Module.Basis (Fin m) K L)
    (unit : Fin m → K) (table : Fin m → Fin m → Fin m → K)
    (hu : unit = b.equivFun 1) (ht : ∀ i j, table i j = b.equivFun (b i * b j))
    (x : Fin n → L) (y : L) :
    scalarZeroTest unit table (fun i => b.equivFun (x i)) (b.equivFun y) =
      localTest (K := K) x y := by
  funext k
  apply Bool.eq_iff_iff.mpr
  rw [scalarZeroTest, localTest, decide_eq_true_eq, decide_eq_true_eq, sub_eq_zero,
    ← b.equivFun.symm.injective.eq_iff, scalarEval_decode b unit table hu ht,
    LinearEquiv.symm_apply_apply]

#print axioms scalarZeroTest_local
end Q473Plus.Effect.FiniteProof
