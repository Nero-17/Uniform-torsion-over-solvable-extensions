import SearchProject21Closed
import SearchProject21Top
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)





structure DiagramData (a : wideNode J D) where
  E : List (EquationCode (baseIndex a.1 ⊕ pointIndex J a.1))
  G : List (EquationCode (baseIndex a.1 ⊕ pointIndex J a.1))
  n : ℕ
  baseSlots : (baseIndex a.1 ⊕ pointIndex J a.1) ≃ Fin n
  q : ∀ i, Query (F a.2.1) (PrefixSlots (baseIndex a.1) (pointIndex J a.1) i)
  u : ℕ → ProjectedTable J a
  width : ℕ → ℕ
  layout : ∀ i, RowSlots (baseIndex a.1) (pointIndex J a.1) i ≃ Fin (width i)
  pick : ∀ i, baseIndex (u i).key → baseIndex a.1 ⊕ (Fin i × pointIndex J a.1)
  depth : ℕ
  dim : ℕ
  rank : ℕ
  lastSlots : PrefixSlots (baseIndex a.1) (pointIndex J a.1) depth ≃ Fin dim
  graph : Query (F a.2.1) (Fin rank ⊕ Fin dim)
  outside : Query (F a.2.1) (Fin rank)

variable {J F} {a : wideNode J D}
def DiagramData.children (z : DiagramData J F a) :=
  (List.range z.depth).map (fun i => (z.u i).node)

def DiagramData.first (z : DiagramData J F a) :=
  restrictTable J a z.E z.G

def DiagramData.diagram (z : DiagramData J F a) : Diagram (F a.2.1) where
  p := z.dim
  r := z.rank
  base := baseClosed z.baseSlots
    (rowFormula (layerCoeff F cs f N a.2.1) z.baseSlots a.2.2.1 a.2.2.2)
    (rowFormula (layerCoeff F cs f N a.2.1) z.baseSlots z.E z.G) z.q
  rows := fun i => boundRow J F cs f N a z.q i (z.u i) (z.layout i) (z.pick i)
  dom := rename z.lastSlots (z.q z.depth)
  graph := z.graph
  outside := z.outside

theorem DiagramData.child (z : DiagramData J F a) (i : ℕ) (h : i < z.children.length) :
    z.children[i]?.getD z.first = (z.u i).node := by
  have hi : i < z.depth := by simpa [children] using h
  rw [List.getElem?_eq_getElem h]
  simp [children,hi]

#print axioms DiagramData.child
end Q473Plus.Effect.FiniteProof.Project19
