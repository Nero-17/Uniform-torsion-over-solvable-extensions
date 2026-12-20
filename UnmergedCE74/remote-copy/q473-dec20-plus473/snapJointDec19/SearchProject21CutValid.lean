import SearchProject21Cut
import SearchProject21ValidPrefix
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

variable {I : Type} {J : I → Type} {D : ℕ}
    {F : ℕ → Type} [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ) {a : wideNode J D}

theorem DiagramData.cut_expand_children (z : DiagramData J F a) (fallback : ∀ i, RowData J a i) :
    (z.cut.expand fallback).children = z.children := by
  unfold children
  apply List.map_congr_left
  intro i hi
  exact congrArg (fun r : RowData J a i => r.u.node)
    (z.cut_row fallback i (List.mem_range.mp hi))

theorem DiagramData.cut_expand_valid (z : DiagramData J F a) (fallback : ∀ i, RowData J a i) :
    ((z.cut.expand fallback).diagram cs f N).tests.Valid z.depth ↔
      (z.diagram cs f N).tests.Valid z.depth := by
  refine valid_prefix cs f N (z.cut.expand fallback) z rfl rfl rfl
    HEq.rfl HEq.rfl HEq.rfl (z.cut_q fallback) ?_ ?_
  · simp only [diagram, baseClosed, z.cut_q fallback 0 (Nat.zero_le _)] <;> rfl
  · intro i hi
    have h : i < z.depth := hi
    have he := congrArg (fun r : RowData J a i =>
      boundRow J F cs f N a (z.cut.expand fallback).q i r.u r.layout r.pick)
      (z.cut_row fallback i h)
    refine he.trans ?_
    change boundRow J F cs f N a (z.cut.expand fallback).q i (z.u i) (z.layout i) (z.pick i) =
      boundRow J F cs f N a z.q i (z.u i) (z.layout i) (z.pick i)
    simp only [boundRow, z.cut_q fallback i (Nat.le_of_lt h), z.cut_q fallback (i+1) h]

#print axioms DiagramData.cut_expand_children
#print axioms DiagramData.cut_expand_valid
end Q473Plus.Effect.FiniteProof.Project19
