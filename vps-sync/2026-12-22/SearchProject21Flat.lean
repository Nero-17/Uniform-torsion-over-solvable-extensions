import SearchProject21Projection
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)



noncomputable def flatRow {ι K : Type} [Field K] {n : ℕ} (slots : ι ≃ Fin n)
    (x : ι → K) : Fin n → AlgebraicClosure K :=
  fun i => algebraMap K (AlgebraicClosure K) (x (slots.symm i))

theorem flatRow_comp {ι K : Type} [Field K] {n : ℕ} (slots : ι ≃ Fin n)
    (x : ι → K) : flatRow slots x ∘ slots = algebraMap K (AlgebraicClosure K) ∘ x := by
  funext i
  simp only [flatRow,Function.comp_apply,Equiv.symm_apply_apply]

theorem projectedChild (a b : wideNode J D) (m : ℕ)
    (p : ImageCoordinates J F cs f N a (Finset.range m))
    (base : baseIndex b.1 → F b.2.1)
    (idx : pointIndex J b.1 ≃ pointIndex J a.1)
    (emb : F a.2.1 →+* F b.2.1)
    {n : ℕ} (slots : (baseIndex b.1 ⊕ pointIndex J b.1) ≃ Fin n) :
    Nonempty (RowTransport J F cs f N a b m p (fun j =>
      holds id (rowFormula (layerCoeff F cs f N b.2.1) slots b.2.2.1 b.2.2.2)
        (flatRow slots (Sum.elim base (transportPoint J F a b idx emb (p.point j)))))) :=
  rowProjection J F cs f N a b m p base idx emb slots _ (fun _ _ => flatRow_comp slots _)

#print axioms projectedChild
end Q473Plus.Effect.FiniteProof.Project19
