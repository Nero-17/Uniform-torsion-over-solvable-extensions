import SearchRootResidue

namespace Q473Plus.Effect.FiniteProof.Extend19
open Degree
variable {K J : Type} [Field K]

def runChartTerm (c : ℕ → K) (v : J → K) : EquationCode J → K
  | [] => 0
  | (a, js) :: rest => c a * (js.map v).prod + runChartTerm c v rest

theorem runChartTerm_eq (c : ℕ → K) (v : J → K) (s : EquationCode J) :
    runChartTerm c v s = MvPolynomial.aeval v (decodeEquation c s) := by
  induction s with
  | nil => simp [runChartTerm, decodeEquation]
  | cons t s ih =>
    obtain ⟨a, js⟩ := t
    have p : MvPolynomial.aeval v
        ((js.map (fun i => MvPolynomial.X i : J → MvPolynomial J K)).prod) =
        (js.map v).prod := by
      induction js with
      | nil => simp
      | cons j js h => simp only [List.map_cons, List.prod_cons, map_mul,
          MvPolynomial.aeval_X, h]
    simp only [runChartTerm, decodeEquation, map_add, map_mul, MvPolynomial.aeval_C, p, ih]
    rfl

variable [DecidableEq K]

def runChartZero (c : ℕ → K) (mul : ℕ → ℕ → ℕ) (one neg d : ℕ)
    (v : Fin d ⊕ J × Fin d → K) (s : EquationCode J) : Bool :=
  let r := residueU mul one neg d s
  (List.finRange d).all fun i => decide (runChartTerm c v (coeffU r i.val) = 0)

theorem runChartZero_eq (c : ℕ → K) (mul : ℕ → ℕ → ℕ) (one neg d : ℕ)
    (hm : ∀ a b, c (mul a b) = c a * c b) (h1 : c one = 1) (hn : c neg = -1)
    (v : Fin d ⊕ J × Fin d → K) (s : EquationCode J) :
    runChartZero c mul one neg d v s = true ↔
      ∀ i : Fin d, MvPolynomial.aeval v
        ((universalResidue d (decodeEquation c s)).coeff i.val) = 0 := by
  simp [runChartZero, runChartTerm_eq, decodeCoeffU,
    evalResidueU c mul one neg d hm h1 hn]

def runChartHit (c : ℕ → K) (mul : ℕ → ℕ → ℕ) (one neg d : ℕ)
    (a : Fin d → K) (E U : List (EquationCode J))
    (xs : List (J × Fin d → K)) : Bool :=
  xs.any fun x =>
    let test := runChartZero c mul one neg d (Sum.elim a x)
    E.all test && U.all fun s => !(test s)

theorem runChartHit_iff (c : ℕ → K) (mul : ℕ → ℕ → ℕ) (one neg d : ℕ)
    (hm : ∀ a b, c (mul a b) = c a * c b) (h1 : c one = 1) (hn : c neg = -1)
    (a : Fin d → K) (E U : List (EquationCode J)) (xs : List (J × Fin d → K)) :
    runChartHit c mul one neg d a E U xs = true ↔
      ∃ x ∈ xs,
        (∀ s ∈ E, ∀ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
          ((universalResidue d (decodeEquation c s)).coeff i.val) = 0) ∧
        (∀ s ∈ U, ¬ ∀ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
          ((universalResidue d (decodeEquation c s)).coeff i.val) = 0) := by
  have flip (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  simp only [runChartHit, List.any_eq_true, Bool.and_eq_true, List.all_eq_true,
    flip, runChartZero_eq c mul one neg d hm h1 hn]

#print axioms runChartHit_iff
end Q473Plus.Effect.FiniteProof.Extend19
