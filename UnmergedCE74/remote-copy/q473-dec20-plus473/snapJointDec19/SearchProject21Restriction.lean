import SearchProject21Formula
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)



def restrictTable (a : wideNode J D)
    (E G : List (EquationCode (baseIndex a.1 ⊕ pointIndex J a.1))) :
    wideNode J D := ⟨a.1,a.2.1,a.2.2.1 ++ E,a.2.2.2 ++ G⟩

theorem rowRestriction (a : wideNode J D) (m : ℕ)
    (p : ImageCoordinates J F cs f N a (Finset.range m))
    (E G : List (EquationCode (baseIndex a.1 ⊕ pointIndex J a.1)))
    {n : ℕ} (slots : baseIndex a.1 ⊕ pointIndex J a.1 → Fin n)
    (row : ℕ → Fin n → AlgebraicClosure (F a.2.1))
    (compat : ∀ j < m, row j ∘ slots = algebraMap (F a.2.1) (AlgebraicClosure (F a.2.1)) ∘
      Sum.elim p.base (p.point j)) :
    Nonempty (RowTransport J F cs f N a (restrictTable J a E G) m p (fun j =>
      holds id (rowFormula (layerCoeff F cs f N a.2.1) slots E G) (row j))) := by
  refine ⟨⟨p.base,Equiv.refl _,RingHom.id _,?_⟩⟩
  intro j hj hs hk
  let enc := layerCoeff F cs f N a.2.1
  change satisfies ((a.2.2.1 ++ E).map (decodeEquation enc))
    ((a.2.2.2 ++ G).map (decodeEquation enc)) (Sum.elim p.base (p.point j))
  rw [List.map_append,List.map_append,rowAppendSat]
  exact ⟨hs,(rowFormula_spec enc slots E G _ _ (compat j hj)).mp hk⟩

#print axioms rowRestriction
end Q473Plus.Effect.FiniteProof.Project19
