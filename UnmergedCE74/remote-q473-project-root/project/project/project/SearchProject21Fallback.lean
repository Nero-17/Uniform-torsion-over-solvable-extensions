import SearchProject21FiniteRow

namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

variable {I : Type} (J : I → Type) {D : ℕ}
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))

def defaultRow (a : wideNode J D) (i : ℕ) : RowData J a i := by
  let e := (Equiv.sumCongr (eB a.1)
    ((Equiv.prodCongr (Equiv.refl (Fin i)) (eX a.1)).trans finProdFinEquiv)).trans finSumFinEquiv
  exact ⟨⟨a.1, Equiv.refl _, a.2.2.1, a.2.2.2⟩, p a.1 + i * r a.1 + r a.1,
    (Equiv.sumCongr e (eX a.1)).trans finSumFinEquiv, Sum.inl⟩

theorem defaultRow_node (a : wideNode J D) (i : ℕ) :
    (defaultRow J eB eX a i).u.node = a := rfl

#print axioms defaultRow
#print axioms defaultRow_node
end Q473Plus.Effect.FiniteProof.Project19
