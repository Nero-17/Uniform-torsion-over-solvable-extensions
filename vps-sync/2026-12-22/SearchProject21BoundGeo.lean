import SearchProject21OrderedGeo
import SearchProject21Opens
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)




theorem boundGeo (a : wideNode J D) (fs : List (wideNode J D)) (d : Diagram (F a.2.1))
    (m : ℕ) (p : ImageCoordinates J F cs f N a (Finset.range m))
    (E G₀ : List (EquationCode (baseIndex a.1 ⊕ pointIndex J a.1)))
    {n : ℕ} (baseSlots : (baseIndex a.1 ⊕ pointIndex J a.1) ≃ Fin n)
    (q : ∀ i, Query (F a.2.1) (PrefixSlots (baseIndex a.1) (pointIndex J a.1) i))
    (small : holds id d.base (Empty.elim : Empty → AlgebraicClosure (F a.2.1)) → ¬ orderedOpen p.base p.point q [] →
      ∀ j < m, holds id (rowFormula (layerCoeff F cs f N a.2.1) baseSlots E G₀)
        (flatRow baseSlots (Sum.elim p.base (p.point j))))
    (u : ℕ → ProjectedTable J a)
    (layout : ∀ i, RowSlots (baseIndex a.1) (pointIndex J a.1) i ≃ Fin (d.rows i).width)
    (pick : ∀ i, baseIndex (u i).key → baseIndex a.1 ⊕ (Fin i × pointIndex J a.1))
    (binding : ∀ i < fs.length, fs[i]?.getD (restrictTable J a E G₀) = (u i).node ∧
      (d.rows i).child = (u i).query F cs f N (projectionSlots (layout i) (pick i) (u i).idx) ∧
      (d.rows i).source = rowFormula (layerCoeff F cs f N a.2.1) (sourceSlots (layout i)) a.2.2.1 a.2.2.2)
    (opens : ∀ i < fs.length,
      (d.rows i).prior = rename (fun t => layout i (.inl t)) (q i) ∧
      (d.rows i).nextOpen = rename (insertHead (layout i)) (q (i+1)))
    (coord : List ℕ → Fin d.p → AlgebraicClosure (F a.2.1))
    (top : ∀ xs : List ℕ, xs.length = fs.length → (∀ x ∈ xs, x < m) →
      orderedOpen p.base p.point q xs → holds id d.dom (coord xs))
    {G T : Type} (act : G → (Fin d.r → AlgebraicClosure (F a.2.1)) → Fin d.r → AlgebraicClosure (F a.2.1))
    (stable : ∀ xs σ y, holds id d.graph (Sum.elim y (coord xs)) →
      holds id d.graph (Sum.elim (act σ y) (coord xs)))
    (target : Set (Fin d.r → AlgebraicClosure (F a.2.1))) (exception : T → Set (Fin d.r → AlgebraicClosure (F a.2.1)))
    (receipt : T → Prop) (t : T) (checked : receipt t)
    (sound : ∀ u, receipt u → ∀ y ∈ target, (∀ σ, act σ y = y) → y ∈ exception u)
    (off : ∀ y, holds id d.outside y → y ∈ target ∧ y ∉ exception t) :
    GeoInput J F cs f N a (restrictTable J a E G₀) fs d m p := by
  refine orderedGeo J F cs f N a fs d m p E G₀ baseSlots (orderedOpen p.base p.point q)
    small u layout pick binding ?_ coord top act stable target exception receipt t checked sound off
  intro xs hl _ ho j _
  rw [(opens _ hl).1,(opens _ hl).2]
  exact ⟨(orderedPrior xs p.base p.point q (layout _) j).mpr ho,
    (orderedNext xs p.base p.point q (layout _) j).symm⟩

#print axioms boundGeo
end Q473Plus.Effect.FiniteProof.Project19
