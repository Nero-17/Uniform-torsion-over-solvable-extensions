import SearchExtend19Syntax
import SearchLeaf

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19
variable {I R K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def word (one : R) : List I → Formula R I
  | [] => .coeff one
  | i :: l => .mul (.var i) (word one l)

def equation (zero one : R) (enc : ℕ → R) : EquationCode I → Formula R I
  | [] => .coeff zero
  | (a,l) :: t => .add (.mul (.coeff (enc a)) (word one l)) (equation zero one enc t)

def equations (zero one : R) (enc : ℕ → R) : List (EquationCode I) → Query R I
  | [] => .atom (.zero (.coeff zero))
  | p :: l => .both (.atom (.zero (equation zero one enc p))) (equations zero one enc l)

def openChart (zero one : R) (enc : ℕ → R) (E : List (EquationCode I))
    (g : EquationCode I) : Query R I :=
  .both (equations zero one enc E) (rowNeg one (.atom (.zero (equation zero one enc g))))

variable (zero one : R) (enc : ℕ → R) (c : R → K)
    (hz : c zero = 0) (ho : c one = 1)

include ho in
theorem word_spec (l : List I) :
    (word one l).poly c = (l.map (fun i => MvPolynomial.X i : I → MvPolynomial I K)).prod := by
  induction l with
  | nil => simp [word,Formula.poly,ho]
  | cons a l ih => simp only [word,Formula.poly,ih,List.map_cons,List.prod_cons]

include hz ho in
theorem equation_spec (p : EquationCode I) :
    (equation zero one enc p).poly c = decodeEquation (c ∘ enc) p := by
  induction p with
  | nil => simp [equation,Formula.poly,hz,decodeEquation]
  | cons a l ih =>
    obtain ⟨b,t⟩ := a
    simp only [equation,Formula.poly,word_spec one c ho,ih,decodeEquation,Function.comp_apply]

include hz ho in
theorem equations_spec (E : List (EquationCode I)) (x : I → Ω) :
    holds c (equations zero one enc E) x ↔
      ∀ p ∈ E.map (decodeEquation (c ∘ enc)), MvPolynomial.aeval x p = 0 := by
  induction E with
  | nil => simp [equations,holds,Test.holds,Formula.poly,hz]
  | cons p l ih =>
    rw [equations,holds,ih]
    simp [holds,Test.holds,equation_spec zero one enc c hz ho]

include hz ho in
theorem openChart_spec (E : List (EquationCode I)) (g : EquationCode I) (x : I → Ω) :
    holds c (openChart zero one enc E g) x ↔
      (∀ p ∈ E.map (decodeEquation (c ∘ enc)), MvPolynomial.aeval x p = 0) ∧
      MvPolynomial.aeval x (decodeEquation (c ∘ enc) g) ≠ 0 := by
  rw [openChart,holds,equations_spec zero one enc c hz ho,rowNeg_spec c one ho]
  simp only [holds,Test.holds,equation_spec zero one enc c hz ho,ne_eq]

#print axioms openChart_spec
end Q473Plus.Effect.FiniteProof.Leaf19
