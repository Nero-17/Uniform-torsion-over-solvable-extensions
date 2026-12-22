import SearchProject21Flat
import SearchProject21Restriction
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)





theorem restrictedBase (a : wideNode J D) (m : ℕ)
    (p : ImageCoordinates J F cs f N a (Finset.range m))
    (E G : List (EquationCode (baseIndex a.1 ⊕ pointIndex J a.1)))
    {n : ℕ} (slots : (baseIndex a.1 ⊕ pointIndex J a.1) ≃ Fin n)
    (ok : ∀ j < m, holds id (rowFormula (layerCoeff F cs f N a.2.1) slots E G)
      (flatRow slots (Sum.elim p.base (p.point j)))) :
    Nonempty (RowTransport J F cs f N a (restrictTable J a E G) m p (fun _ => True)) := by
  obtain ⟨r⟩ := rowRestriction J F cs f N a m p E G slots
    (fun j => flatRow slots (Sum.elim p.base (p.point j))) (fun _ _ => flatRow_comp slots _)
  exact ⟨⟨r.base,r.idx,r.emb,fun j hj h _ => r.sat j hj h (ok j hj)⟩⟩

#print axioms restrictedBase
end Q473Plus.Effect.FiniteProof.Project19
