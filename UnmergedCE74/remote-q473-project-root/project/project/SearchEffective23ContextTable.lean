import SearchEffective23Context
namespace Q473Plus.Effect.FiniteProof.RationalCode
variable {L : Type*} [Field L] [Algebra ℚ L] {m d : ℕ}
  (encode : ℚ → Code) (basis : Module.Basis (Fin m) ℚ L) (x : Fin d → L)

theorem basisContext_table (h : ∀ q, value (encode q) = q) :
    decodedTable (basisContext encode basis x) =
      (fun i j : Fin m => basis.equivFun (basis i * basis j)) := by
  funext i j k
  change Fin m at i j k
  simp [decodedTable, entry, readRow, basisContext, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem, i.isLt, j.isLt, k.isLt, h]

#print axioms basisContext_table
end Q473Plus.Effect.FiniteProof.RationalCode
