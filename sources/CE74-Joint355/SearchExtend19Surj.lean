import SearchExtend19Syntax

namespace Q473Plus.Effect.FiniteProof.Extend19
variable {K ι : Type} [Field K]

theorem decodeAppend (c : ℕ → K) (s t : EquationCode ι) :
    decodeEquation c (s ++ t) = decodeEquation c s + decodeEquation c t := by
  induction s with
  | nil => simp [decodeEquation]
  | cons a s ih =>
    obtain ⟨a,is⟩ := a
    simp only [List.cons_append,decodeEquation,ih,add_assoc]

theorem decodeMul (c : ℕ → K) (s : EquationCode ι) (i : ι) :
    decodeEquation c (s.map (fun p => (p.1,i :: p.2))) =
      decodeEquation c s * MvPolynomial.X i := by
  induction s with
  | nil => simp [decodeEquation]
  | cons a s ih =>
    obtain ⟨a,is⟩ := a
    simp only [List.map_cons,decodeEquation,List.prod_cons,ih,add_mul]
    ac_rfl

theorem encodeEquation (c : ℕ → K) (hc : Function.Surjective c)
    (p : MvPolynomial ι K) : ∃ s, decodeEquation c s = p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨n,rfl⟩ := hc a
    exact ⟨[(n,[])],by simp [decodeEquation]⟩
  | add p q hp hq =>
    obtain ⟨s,rfl⟩ := hp
    obtain ⟨t,rfl⟩ := hq
    exact ⟨s ++ t,decodeAppend c s t⟩
  | mul_X p i hp =>
    obtain ⟨s,rfl⟩ := hp
    exact ⟨_,decodeMul c s i⟩

#print axioms encodeEquation
end Q473Plus.Effect.FiniteProof.Extend19
