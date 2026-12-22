import SearchProject21Atlas
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)






variable {J F} {a : wideNode J D}
theorem DiagramData.geo (z : DiagramData J F a)
    (m : ℕ) (p : ImageCoordinates J F cs f N a (Finset.range m))
    {G T : Type} (act : G → (Fin z.rank → AlgebraicClosure (F a.2.1)) → Fin z.rank → AlgebraicClosure (F a.2.1))
    (stable : ∀ xs σ y, holds id z.graph (Sum.elim y (orderedCoord p.base p.point z.lastSlots xs)) →
      holds id z.graph (Sum.elim (act σ y) (orderedCoord p.base p.point z.lastSlots xs)))
    (target : Set (Fin z.rank → AlgebraicClosure (F a.2.1))) (exception : T → Set (Fin z.rank → AlgebraicClosure (F a.2.1)))
    (receipt : T → Prop) (t : T) (checked : receipt t)
    (sound : ∀ u, receipt u → ∀ y ∈ target, (∀ σ, act σ y = y) → y ∈ exception u)
    (off : ∀ y, holds id z.outside y → y ∈ target ∧ y ∉ exception t) :
    GeoInput J F cs f N a z.first z.children (z.diagram cs f N) m p := by
  refine boundGeo J F cs f N a z.children (z.diagram cs f N) m p z.E z.G z.baseSlots z.q
    ?_ z.u z.layout z.pick ?_ ?_ (orderedCoord p.base p.point z.lastSlots) ?_
    act stable target exception receipt t checked sound off
  · exact baseClosed_small z.baseSlots
      (rowFormula (layerCoeff F cs f N a.2.1) z.baseSlots a.2.2.1 a.2.2.2)
      (rowFormula (layerCoeff F cs f N a.2.1) z.baseSlots z.E z.G) z.q p.base p.point m
      (sourceRow J F cs f N a m p z.baseSlots)
  · exact fun i hi => ⟨z.child i hi,rfl,rfl⟩
  · exact fun _ _ => ⟨rfl,rfl⟩
  · intro xs hl _ ho
    have hx : xs.length = z.depth := by simpa [children] using hl
    exact orderedTop p.base p.point z.q (z.diagram cs f N) z.lastSlots rfl xs hx ho

#print axioms DiagramData.geo
end Q473Plus.Effect.FiniteProof.Project19
