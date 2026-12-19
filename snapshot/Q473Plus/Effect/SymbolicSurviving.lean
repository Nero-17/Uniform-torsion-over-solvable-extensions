import Q473Plus.Effect.DetFormula
import Q473Plus.Effect.DomainTest
import Q473Plus.Effect.EquationCrossChart
import Q473Plus.Effect.JacobianCode
namespace Q473Plus.Effect.Payload
open Atlas LineProjector
variable {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    {n k m : ℕ}

def minorCode (P : Matrix (Fin n) (Fin n) (Formula K (Fin n)))
    (σ : Fin m → Fin n) : Formula K (Fin n) :=
  detFormula (Matrix.of fun a b => P (σ b) (σ a))

def symbolicSurviving (P : Matrix (Fin n) (Fin n) (Formula K (Fin n)))
    (σ : Fin k → Fin m → Fin n) (test : Formula K (Fin n) → Bool) : Finset (Fin k) :=
  Finset.univ.filter fun i => test (minorCode P (σ i)) ≠ true

variable [Encodable K] [DecidableEq K] [DecidableEq R] [Algebra.Smooth K R]
    (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (E : List (Formula K (Fin n))) (rel : relations x E)

def symbolicChartList (σ : Fin k → Fin m → Fin n) :
    {s : Finset (Fin k) // s = surviving (minorProjector (jacobianSearch x full E rel).val σ)} := by
  let test := domainTest x E rel
  let P := jacobianCode x full E rel test.val test.property
  refine ⟨symbolicSurviving P.val σ test.val,?_⟩
  have hz (p) : test.val p = true ↔ chartExpression x p = 0 := by
    rw [test.property,← rel,RingHom.mem_ker]
    exact (congrArg (· = 0) (expression_aeval x p)).to_iff
  ext i
  simp only [symbolicSurviving,surviving,Finset.mem_filter,Finset.mem_univ,true_and,
    ne_eq,hz,minorCode,detFormula_eval,minorProjector,Matrix.of_apply,← P.property]
  rfl

end Q473Plus.Effect.Payload
