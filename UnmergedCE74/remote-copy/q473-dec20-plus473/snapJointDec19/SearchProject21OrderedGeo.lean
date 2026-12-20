import SearchProject21Ordered
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)




theorem orderedGeo (a : wideNode J D) (fs : List (wideNode J D)) (d : Diagram (F a.2.1))
    (m : ℕ) (p : ImageCoordinates J F cs f N a (Finset.range m))
    (E G₀ : List (EquationCode (baseIndex a.1 ⊕ pointIndex J a.1)))
    {n : ℕ} (baseSlots : (baseIndex a.1 ⊕ pointIndex J a.1) ≃ Fin n)
    (op : List ℕ → Prop)
    (small : holds id d.base (Empty.elim : Empty → AlgebraicClosure (F a.2.1)) → ¬ op [] →
      ∀ j < m, holds id (rowFormula (layerCoeff F cs f N a.2.1) baseSlots E G₀)
        (flatRow baseSlots (Sum.elim p.base (p.point j))))
    (u : ℕ → ProjectedTable J a)
    (layout : ∀ i, RowSlots (baseIndex a.1) (pointIndex J a.1) i ≃ Fin (d.rows i).width)
    (pick : ∀ i, baseIndex (u i).key → baseIndex a.1 ⊕ (Fin i × pointIndex J a.1))
    (binding : ∀ i < fs.length, fs[i]?.getD (restrictTable J a E G₀) = (u i).node ∧
      (d.rows i).child = (u i).query F cs f N (projectionSlots (layout i) (pick i) (u i).idx) ∧
      (d.rows i).source = rowFormula (layerCoeff F cs f N a.2.1) (sourceSlots (layout i)) a.2.2.1 a.2.2.2)
    (prior : ∀ xs : List ℕ, xs.length < fs.length → (∀ x ∈ xs, x < m) → op xs →
      ∀ j < m, holds id (d.rows xs.length).prior (orderedRow xs p.base p.point (layout xs.length) j) ∧
        (op (j :: xs) ↔ holds id (d.rows xs.length).nextOpen (orderedRow xs p.base p.point (layout xs.length) j)))
    (coord : List ℕ → Fin d.p → AlgebraicClosure (F a.2.1))
    (top : ∀ xs : List ℕ, xs.length = fs.length → (∀ x ∈ xs, x < m) →
      op xs → holds id d.dom (coord xs))
    {G T : Type} (act : G → (Fin d.r → AlgebraicClosure (F a.2.1)) → Fin d.r → AlgebraicClosure (F a.2.1))
    (stable : ∀ xs σ y, holds id d.graph (Sum.elim y (coord xs)) →
      holds id d.graph (Sum.elim (act σ y) (coord xs)))
    (target : Set (Fin d.r → AlgebraicClosure (F a.2.1))) (exception : T → Set (Fin d.r → AlgebraicClosure (F a.2.1)))
    (receipt : T → Prop) (t : T) (checked : receipt t)
    (sound : ∀ u, receipt u → ∀ y ∈ target, (∀ σ, act σ y = y) → y ∈ exception u)
    (off : ∀ y, holds id d.outside y → y ∈ target ∧ y ∉ exception t) :
    GeoInput J F cs f N a (restrictTable J a E G₀) fs d m p := by
  refine currentGeo J F cs f N a fs d m p E G₀ baseSlots op
    (fun xs => orderedRow xs p.base p.point (layout xs.length)) small u
    (fun i => projectionSlots (layout i) (pick i) (u i).idx)
    (fun i => sourceSlots (layout i)) binding
    (fun xs => orderedBase xs p.base p.point ∘ pick xs.length) ?_
    coord top act stable target exception receipt t checked sound off
  intro xs hl hx ho j hj
  exact ⟨orderedProjection xs p.base p.point (layout xs.length) j (pick xs.length) (u xs.length).idx,
    orderedSource xs p.base p.point (layout xs.length) j,prior xs hl hx ho j hj⟩

#print axioms orderedGeo
end Q473Plus.Effect.FiniteProof.Project19
