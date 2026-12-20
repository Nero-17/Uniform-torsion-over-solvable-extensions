import SearchProject21RowCode
import SearchProject21QueryCode
import SearchProject21Pi
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19
variable {I : Type} (J : I → Type) [Encodable I] {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Encodable (F n)]
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))
set_option synthInstance.maxSize 6000

def finiteDiagramCode (a : wideNode J D) : Encodable (FiniteDiagram J F a) := by
  letI := Encodable.ofEquiv _ (eB a.1)
  letI := Encodable.ofEquiv _ (eX a.1)
  letI : Encodable (List (EquationCode (baseIndex a.1 ⊕ pointIndex J a.1))) := by
    unfold EquationCode
    infer_instance
  letI : ∀ n : ℕ, Encodable ((baseIndex a.1 ⊕ pointIndex J a.1) ≃ Fin n) :=
    fun n => slotEquivCode ((Equiv.sumCongr (eB a.1) (eX a.1)).trans finSumFinEquiv)
      (Equiv.refl (Fin n))
  letI : ∀ d w : ℕ, Encodable (PrefixSlots (baseIndex a.1) (pointIndex J a.1) d ≃ Fin w) :=
    fun d w => slotEquivCode ((Equiv.sumCongr (eB a.1)
      ((Equiv.prodCongr (Equiv.refl (Fin d)) (eX a.1)).trans finProdFinEquiv)).trans finSumFinEquiv)
      (Equiv.refl (Fin w))
  letI : ∀ i : ℕ, Encodable (RowData J a i) := rowDataCode J eB eX a
  letI : ∀ d : ℕ, Encodable (∀ i : Fin d, RowData J a i.val) :=
    fun d => depFinCode d (fun i => RowData J a i.val)
  letI : ∀ d : ℕ, Encodable (∀ i : Fin d,
      Query (F a.2.1) (PrefixSlots (baseIndex a.1) (pointIndex J a.1) i.val)) :=
    fun d => depFinCode d (fun i => Query (F a.2.1) (PrefixSlots (baseIndex a.1) (pointIndex J a.1) i.val))
  exact Encodable.ofEquiv (Σ n : ℕ, Σ d : ℕ, Σ w : ℕ, Σ k : ℕ,
    List (EquationCode (baseIndex a.1 ⊕ pointIndex J a.1)) ×
    List (EquationCode (baseIndex a.1 ⊕ pointIndex J a.1)) ×
    ((baseIndex a.1 ⊕ pointIndex J a.1) ≃ Fin n) ×
    (∀ i : Fin (d+1), Query (F a.2.1) (PrefixSlots (baseIndex a.1) (pointIndex J a.1) i.val)) ×
    (∀ i : Fin d, RowData J a i.val) ×
    (PrefixSlots (baseIndex a.1) (pointIndex J a.1) d ≃ Fin w) ×
    Query (F a.2.1) (Fin k ⊕ Fin w) × Query (F a.2.1) (Fin k))
    { toFun := fun z => ⟨z.n,z.depth,z.dim,z.rank,z.E,z.G,z.baseSlots,z.formulas,z.rows,z.lastSlots,z.graph,z.outside⟩
      invFun := fun v => ⟨v.2.2.2.2.1,v.2.2.2.2.2.1,v.1,v.2.2.2.2.2.2.1,v.2.1,
        v.2.2.2.2.2.2.2.1,v.2.2.2.2.2.2.2.2.1,v.2.2.1,v.2.2.2.1,
        v.2.2.2.2.2.2.2.2.2.1,v.2.2.2.2.2.2.2.2.2.2.1,v.2.2.2.2.2.2.2.2.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

#print axioms finiteDiagramCode
end Q473Plus.Effect.FiniteProof.Project19
