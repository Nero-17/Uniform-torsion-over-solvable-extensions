import SearchEffective23RatEncode
import SearchEffective23EvalUse
namespace Q473Plus.Effect.FiniteProof.RationalCode
open Atlas
variable {d : ℕ}

def encodeFormula : Formula ℚ (Fin d) → Formula Code (Fin d)
  | .coeff q => .coeff (encodeRat q)
  | .var i => .var i
  | .sub p q => .sub (encodeFormula p) (encodeFormula q)
  | .add p q => .add (encodeFormula p) (encodeFormula q)
  | .mul p q => .mul (encodeFormula p) (encodeFormula q)

theorem interpreted_encodeFormula (p : Formula ℚ (Fin d)) :
    interpreted (encodeFormula p) = p := by
  induction p <;> simp_all only [encodeFormula, interpreted, value_encodeRat]

theorem executeRows_encodeFormula (c : Context) (p : Formula ℚ (Fin d)) :
    ∃ r, executeRows c (postfixRows (encodeFormula p)) = [r] ∧
      unpack c r = scalarEval (unpack c c.2.1) (decodedTable c)
        (fun i : Fin d => unpack c (c.2.2.2.getD i.val [])) p := by
  simpa only [semantic, interpreted_encodeFormula] using executeRows_correct c (encodeFormula p)

#print axioms executeRows_encodeFormula
end Q473Plus.Effect.FiniteProof.RationalCode
