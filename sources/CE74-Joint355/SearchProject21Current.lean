import SearchProject21Projection
import SearchProject21Base
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)



structure ProjectedTable (a : wideNode J D) where
  key : WidthKey I D
  idx : pointIndex J key ≃ pointIndex J a.1
  eqs : List (EquationCode (baseIndex key ⊕ pointIndex J key))
  neq : List (EquationCode (baseIndex key ⊕ pointIndex J key))

variable {J} {a : wideNode J D}
def ProjectedTable.node (u : ProjectedTable J a) : wideNode J D :=
  ⟨u.key,a.2.1,u.eqs,u.neq⟩

def ProjectedTable.query (u : ProjectedTable J a) {n : ℕ}
    (slots : baseIndex u.key ⊕ pointIndex J u.key → Fin n) :=
  rowFormula (layerCoeff F cs f N a.2.1) slots u.eqs u.neq

theorem ProjectedTable.transport (u : ProjectedTable J a) {m : ℕ}
    (p : ImageCoordinates J F cs f N a (Finset.range m))
    (base : baseIndex u.key → F a.2.1)
    {n : ℕ} (slots : baseIndex u.key ⊕ pointIndex J u.key → Fin n)
    (row : ℕ → Fin n → AlgebraicClosure (F a.2.1))
    (compat : ∀ j < m, row j ∘ slots = algebraMap (F a.2.1) (AlgebraicClosure (F a.2.1)) ∘
      Sum.elim base (p.point j ∘ u.idx)) :
    Nonempty (RowTransport J F cs f N a u.node m p (fun j => holds id (u.query F cs f N slots) (row j))) :=
  rowProjection J F cs f N a u.node m p base u.idx (RingHom.id _) slots row compat

#print axioms ProjectedTable.transport
end Q473Plus.Effect.FiniteProof.Project19
