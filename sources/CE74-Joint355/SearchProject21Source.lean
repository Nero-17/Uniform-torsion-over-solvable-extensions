import SearchProject21Flat
import SearchProject21Restriction
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)




theorem sourceRow (a : wideNode J D) (m : ℕ)
    (p : ImageCoordinates J F cs f N a (Finset.range m))
    {n : ℕ} (slots : (baseIndex a.1 ⊕ pointIndex J a.1) ≃ Fin n)
    (j : ℕ) (hj : j < m) :
    holds id (rowFormula (layerCoeff F cs f N a.2.1) slots a.2.2.1 a.2.2.2)
      (flatRow slots (Sum.elim p.base (p.point j))) :=
  (rowFormula_spec _ _ _ _ _ _ (flatRow_comp slots _)).mpr (p.sat j (Finset.mem_range.mpr hj))

theorem restrictedChild (a : wideNode J D) (m : ℕ)
    (p : ImageCoordinates J F cs f N a (Finset.range m))
    (E G : List (EquationCode (baseIndex a.1 ⊕ pointIndex J a.1)))
    {n : ℕ} (slots : (baseIndex a.1 ⊕ pointIndex J a.1) ≃ Fin n) :
    Nonempty (RowTransport J F cs f N a (restrictTable J a E G) m p (fun j =>
      holds id (rowFormula (layerCoeff F cs f N a.2.1) slots E G)
        (flatRow slots (Sum.elim p.base (p.point j))))) :=
  rowRestriction J F cs f N a m p E G slots _ (fun _ _ => flatRow_comp slots _)

#print axioms sourceRow
#print axioms restrictedChild
end Q473Plus.Effect.FiniteProof.Project19
