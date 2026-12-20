import SearchExtend19

namespace Q473Plus.Effect.FiniteProof.Extend19
variable {K L ι : Type} [Field K] [Field L]

abbrev EquationCode (ι : Type) := List (ℕ × List ι)

noncomputable def decodeEquation (c : ℕ → K) : EquationCode ι → MvPolynomial ι K
  | [] => 0
  | (a,is) :: ts => MvPolynomial.C (c a) *
      (is.map (fun i => MvPolynomial.X i : ι → MvPolynomial ι K)).prod + decodeEquation c ts

theorem decodeEquation_map (c : ℕ → K) (f : K →+* L) (t : EquationCode ι) :
    decodeEquation (fun i => f (c i)) t = MvPolynomial.map f (decodeEquation c t) := by
  induction t with
  | nil => simp [decodeEquation]
  | cons term ts ih =>
    obtain ⟨a,is⟩ := term
    simp only [decodeEquation, map_add, map_mul, MvPolynomial.map_C, ih]
    congr 2
    induction is with
    | nil => simp
    | cons i is h => simp only [List.map_cons, List.prod_cons, map_mul, MvPolynomial.map_X, h]

theorem decodedTable (c : ℕ → K) (f : K →+* L) (ts : List (EquationCode ι)) :
    ts.map (decodeEquation (fun i => f (c i))) =
      (ts.map (decodeEquation c)).map (MvPolynomial.map f) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, decodeEquation_map, ih]

#print axioms decodedTable
end Q473Plus.Effect.FiniteProof.Extend19
