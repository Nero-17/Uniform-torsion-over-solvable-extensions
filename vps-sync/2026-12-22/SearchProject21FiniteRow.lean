import SearchProject21Atlas

namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

variable {I : Type} {J : I → Type} {D : ℕ} {F : ℕ → Type} [∀ n, Field (F n)]
    {a : wideNode J D}

structure RowData (J : I → Type) (a : wideNode J D) (i : ℕ) where
  u : ProjectedTable J a
  width : ℕ
  layout : RowSlots (baseIndex a.1) (pointIndex J a.1) i ≃ Fin width
  pick : baseIndex u.key → baseIndex a.1 ⊕ (Fin i × pointIndex J a.1)

def DiagramData.rowData (z : DiagramData J F a) (i : ℕ) : RowData J a i :=
  ⟨z.u i, z.width i, z.layout i, z.pick i⟩

def RowData.truncate (n : ℕ) (r : ∀ i : ℕ, RowData J a i) :
    ∀ i : Fin n, RowData J a i.val := fun i => r i.val

def RowData.restore {n : ℕ} (fallback : ∀ i : ℕ, RowData J a i)
    (rows : ∀ i : Fin n, RowData J a i.val) (i : ℕ) : RowData J a i :=
  if h : i < n then rows ⟨i,h⟩ else fallback i

theorem RowData.restore_lt {n : ℕ} (fallback : ∀ i : ℕ, RowData J a i)
    (rows : ∀ i : Fin n, RowData J a i.val) (i : ℕ) (h : i < n) :
    RowData.restore fallback rows i = rows ⟨i,h⟩ := by
  unfold RowData.restore
  exact dif_pos h

theorem RowData.restore_truncate {n : ℕ} (fallback r : ∀ i : ℕ, RowData J a i)
    (i : ℕ) (h : i < n) :
    RowData.restore fallback (RowData.truncate n r) i = r i :=
  RowData.restore_lt fallback (RowData.truncate n r) i h

theorem RowData.truncate_restore {n : ℕ} (fallback : ∀ i : ℕ, RowData J a i)
    (rows : ∀ i : Fin n, RowData J a i.val) :
    RowData.truncate n (RowData.restore fallback rows) = rows := by
  funext i
  exact RowData.restore_lt fallback rows i.val i.isLt

#print axioms RowData.restore_truncate
#print axioms RowData.truncate_restore
end Q473Plus.Effect.FiniteProof.Project19
