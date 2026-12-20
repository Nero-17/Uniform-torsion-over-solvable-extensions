import AtlasSeed23Verified
import SearchProject21Closed
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

variable {I : Type} {J : I → Type} {D : ℕ}
    {F : ℕ → Type} [∀ n, Field (F n)] {a : wideNode J D}

theorem seed24Base (d : DiagramData J F a) (cs : ∀ j, ℕ → F j)
    (f : ∀ j, F j →+* F (j+1)) (N : ℕ → ℕ) :
    holds id (d.diagram cs f N).base (Empty.elim : Empty → AlgebraicClosure (F a.2.1)) ↔
    ∀ x : Fin d.n → AlgebraicClosure (F a.2.1),
      holds id (rowFormula (layerCoeff F cs f N a.2.1) d.baseSlots a.2.2.1 a.2.2.2) x →
      ¬ holds id (d.q 0) (x ∘ Sum.elim (fun b => d.baseSlots (.inl b))
        (fun v : Fin 0 × pointIndex J a.1 => Fin.elim0 v.1)) →
      holds id (rowFormula (layerCoeff F cs f N a.2.1) d.baseSlots d.E d.G) x := by
  unfold DiagramData.diagram
  dsimp only
  rw [baseClosed, rowCheck_spec]
  apply forall_congr'
  intro x
  rw [holds, rowNeg_spec id (1 : F a.2.1) rfl, holds_rename]
  exact ⟨fun h hs ho => h ⟨hs, ho⟩, fun h hx => h hx.1 hx.2⟩

#print axioms seed24Base
end Q473Plus.Effect.FiniteProof.Project19
