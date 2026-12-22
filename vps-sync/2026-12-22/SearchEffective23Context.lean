import SearchEffective23EvalUse
namespace Q473Plus.Effect.FiniteProof.RationalCode
variable {L : Type*} [Field L] [Algebra ℚ L] {m d : ℕ}
  (encode : ℚ → Code) (basis : Module.Basis (Fin m) ℚ L) (x : Fin d → L)

noncomputable def basisContext : Context :=
  (m, List.ofFn (fun i => encode (basis.equivFun 1 i)),
    List.ofFn (fun k : Fin m => List.ofFn (fun i : Fin m => List.ofFn
      (fun j : Fin m => encode (basis.equivFun (basis i * basis j) k)))),
    List.ofFn (fun i : Fin d => List.ofFn (fun k => encode (basis.equivFun (x i) k))))

theorem basisContext_unit (h : ∀ q, value (encode q) = q) :
    unpack (basisContext encode basis x) (basisContext encode basis x).2.1 =
      basis.equivFun 1 := by
  funext i
  change Fin m at i
  simp [unpack, readRow, basisContext, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem, i.isLt, h]

theorem basisContext_var (h : ∀ q, value (encode q) = q) (i : Fin d) :
    unpack (basisContext encode basis x)
      ((basisContext encode basis x).2.2.2.getD i.val []) = basis.equivFun (x i) := by
  funext k
  change Fin m at k
  simp [unpack, readRow, basisContext, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem, i.isLt, k.isLt, h]

#print axioms basisContext_unit
#print axioms basisContext_var
end Q473Plus.Effect.FiniteProof.RationalCode
