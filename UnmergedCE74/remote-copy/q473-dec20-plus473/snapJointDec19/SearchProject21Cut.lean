import SearchProject21FiniteRow
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)






structure FiniteDiagram (a : wideNode J D) where
  E : List (EquationCode (baseIndex a.1 ⊕ pointIndex J a.1))
  G : List (EquationCode (baseIndex a.1 ⊕ pointIndex J a.1))
  n : ℕ
  baseSlots : (baseIndex a.1 ⊕ pointIndex J a.1) ≃ Fin n
  depth : ℕ
  formulas : ∀ i : Fin (depth + 1), Query (F a.2.1) (PrefixSlots (baseIndex a.1) (pointIndex J a.1) i.val)
  rows : ∀ i : Fin depth, RowData J a i.val
  dim : ℕ
  rank : ℕ
  lastSlots : PrefixSlots (baseIndex a.1) (pointIndex J a.1) depth ≃ Fin dim
  graph : Query (F a.2.1) (Fin rank ⊕ Fin dim)
  outside : Query (F a.2.1) (Fin rank)

variable {J F} {a : wideNode J D}
def DiagramData.cut (z : DiagramData J F a) : FiniteDiagram J F a :=
  ⟨z.E,z.G,z.n,z.baseSlots,z.depth,fun i => z.q i.val,fun i => z.rowData i.val,
   z.dim,z.rank,z.lastSlots,z.graph,z.outside⟩

def FiniteDiagram.expand (c : FiniteDiagram J F a) (fallback : ∀ i, RowData J a i) :
    DiagramData J F a :=
  let r := RowData.restore fallback c.rows
  ⟨c.E,c.G,c.n,c.baseSlots,
   fun i => if h : i < c.depth+1 then c.formulas ⟨i,h⟩ else .atom (.zero (.coeff 0)),
   fun i => (r i).u,fun i => (r i).width,fun i => (r i).layout,fun i => (r i).pick,
   c.depth,c.dim,c.rank,c.lastSlots,c.graph,c.outside⟩

theorem DiagramData.cut_q (z : DiagramData J F a) (fallback : ∀ i, RowData J a i)
    (i : ℕ) (h : i ≤ z.depth) : (z.cut.expand fallback).q i = z.q i := by
  simp [cut,FiniteDiagram.expand,Nat.lt_succ_of_le h]

theorem DiagramData.cut_row (z : DiagramData J F a) (fallback : ∀ i, RowData J a i)
    (i : ℕ) (h : i < z.depth) : (z.cut.expand fallback).rowData i = z.rowData i := by
  change RowData.restore fallback (fun k : Fin z.depth => z.rowData k.val) i = _
  exact RowData.restore_lt fallback _ i h

#print axioms DiagramData.cut_q
#print axioms DiagramData.cut_row
end Q473Plus.Effect.FiniteProof.Project19
