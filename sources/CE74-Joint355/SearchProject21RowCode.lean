import SearchProject21FiniteRow
import SearchProject21TableCode

namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

variable {I : Type} (J : I → Type) [Encodable I] {D : ℕ}
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))

def rowDataCode (a : wideNode J D) (i : ℕ) : Encodable (RowData J a i) := by
  let e := (Equiv.sumCongr (eB a.1)
    ((Equiv.prodCongr (Equiv.refl (Fin i)) (eX a.1)).trans finProdFinEquiv)).trans finSumFinEquiv
  let slots := (Equiv.sumCongr e (eX a.1)).trans finSumFinEquiv
  letI := projectedTableCode J eB eX a
  letI := Encodable.ofEquiv _ e
  letI : ∀ x : WidthKey I D, Encodable
      (baseIndex x → baseIndex a.1 ⊕ (Fin i × pointIndex J a.1)) :=
    fun x => slotFunCode (eB x)
  letI : ∀ w : ℕ, Encodable (RowSlots (baseIndex a.1) (pointIndex J a.1) i ≃ Fin w) :=
    fun w => slotEquivCode slots (Equiv.refl (Fin w))
  exact Encodable.ofEquiv (Σ u : ProjectedTable J a, Σ w : ℕ,
    (RowSlots (baseIndex a.1) (pointIndex J a.1) i ≃ Fin w) ×
    (baseIndex u.key → baseIndex a.1 ⊕ (Fin i × pointIndex J a.1)))
    { toFun := fun v => ⟨v.u,v.width,v.layout,v.pick⟩
      invFun := fun v => ⟨v.1,v.2.1,v.2.2.1,v.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

#print axioms rowDataCode
end Q473Plus.Effect.FiniteProof.Project19
