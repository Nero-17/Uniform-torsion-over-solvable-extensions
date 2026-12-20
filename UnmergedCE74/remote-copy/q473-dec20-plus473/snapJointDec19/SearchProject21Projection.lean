import SearchProject21Formula
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)


theorem rowProjection (a b : wideNode J D) (m : ℕ)
    (p : ImageCoordinates J F cs f N a (Finset.range m))
    (base : baseIndex b.1 → F b.2.1)
    (idx : pointIndex J b.1 ≃ pointIndex J a.1)
    (emb : F a.2.1 →+* F b.2.1)
    {n : ℕ} (slots : baseIndex b.1 ⊕ pointIndex J b.1 → Fin n)
    (row : ℕ → Fin n → AlgebraicClosure (F b.2.1))
    (compat : ∀ j < m, row j ∘ slots = algebraMap (F b.2.1) (AlgebraicClosure (F b.2.1)) ∘
      Sum.elim base (transportPoint J F a b idx emb (p.point j))) :
    Nonempty (RowTransport J F cs f N a b m p (fun j =>
      holds id (rowFormula (layerCoeff F cs f N b.2.1) slots b.2.2.1 b.2.2.2) (row j))) := by
  refine ⟨⟨base,idx,emb,?_⟩⟩
  intro j hj _ hk
  exact (rowFormula_spec _ _ _ _ _ _ (compat j hj)).mp hk

#print axioms rowProjection
end Q473Plus.Effect.FiniteProof.Project19
