import Q473Plus.Effect.FibreGeneralType
import Q473Plus.Effect.RealizedBranch
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}
theorem Stage.branchGeneralType (s : Stage a n) (h : s.Valid)
    (prop : a.family.FibreGeneralType) (j : Option (Fin n)) :
    (s.realizedBranch h j).val.family.FibreGeneralType := by
  cases j with
  | none =>
    let := h.irrBase
    change (a.family.closedRebase (a.residualBase s.V (h.op 0 (Nat.zero_le n)).1)).FibreGeneralType
    exact prop.closedRebase (a.residualBase s.V (h.op 0 (Nat.zero_le n)).1)
  | some i =>
    have hp : (a.family.powers.fibrePart s.V i.val).FibreGeneralType := by
      intro L _ _ c
      exact prop.powers a.family.powers s.V i.val (E := L) c
    change ((a.family.powers.fibrePart s.V i.val).closedOverOpen (h.op i.val i.isLt.le).1
      (h.op _ i.isLt).1.isClosed_compl).FibreGeneralType
    exact hp.closedOverOpen (h.op i.val i.isLt.le).1
      (h.op _ i.isLt).1.isClosed_compl
#print axioms Stage.branchGeneralType
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
