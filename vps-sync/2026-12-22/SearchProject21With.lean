import SearchProject21Decode
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19
variable {I : Type} (J : I → Type) [Encodable I] {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Encodable (F n)]
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))


theorem FiniteDiagram.cut_expand {a : wideNode J D} (z : FiniteDiagram J F a)
    (fallback : ∀ i, RowData J a i) : (z.expand fallback).cut = z := by
  have hf : (z.expand fallback).cut.formulas = z.formulas := by
    funext i
    have hi : i.val < z.depth + 1 := i.isLt
    simp only [DiagramData.cut,FiniteDiagram.expand,dif_pos hi] <;> rfl
  have hr : (z.expand fallback).cut.rows = z.rows := by
    exact RowData.truncate_restore fallback z.rows
  change FiniteDiagram.mk z.E z.G z.n z.baseSlots z.depth (z.expand fallback).cut.formulas
    (z.expand fallback).cut.rows z.dim z.rank z.lastSlots z.graph z.outside = z
  rw [hf,hr]

theorem atlasCompleteWith (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (a : wideNode J D) (z : DiagramData J F a)
    (receipt : FiniteDiagram J F a → Prop) (ok : receipt z.cut)
    (valid : (z.diagram cs f N).tests.Valid z.children.length) :
    ∃ w : DiagramData J F a, decodeAtlasData J F eB eX a (encodeAtlasData J F eB eX a z) = some w ∧
      w.first = z.first ∧ w.children = z.children ∧ receipt w.cut ∧
      (w.diagram cs f N).tests.Valid w.children.length := by
  let fb := defaultRow J eB eX a
  refine ⟨_,atlasDecode J F eB eX a z,rfl,z.cut_expand_children fb,?_,?_⟩
  · rw [FiniteDiagram.cut_expand]
    exact ok
  · rw [z.cut_expand_children fb]
    have len : z.children.length = z.depth := by simp [DiagramData.children]
    rw [len] at valid ⊢
    exact (z.cut_expand_valid cs f N fb).mpr valid

#print axioms FiniteDiagram.cut_expand
#print axioms atlasCompleteWith
end Q473Plus.Effect.FiniteProof.Project19
