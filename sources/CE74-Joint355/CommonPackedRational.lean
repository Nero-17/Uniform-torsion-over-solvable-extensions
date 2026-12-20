import CommonRationalGeo
import SearchProject21Atlas
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)






variable {J F} {a : wideNode J D}
theorem DiagramData.rationalInput (z : DiagramData J F a)
    (m : ℕ) (p : ImageCoordinates J F cs f N a (Finset.range m))
    [CharZero (F a.2.1)] {T : Type}
    (target : Set (Fin z.rank → AlgebraicClosure (F a.2.1))) (exception : T → Set (Fin z.rank → AlgebraicClosure (F a.2.1)))
    (receipt : T → Prop) (t : T) (checked : receipt t)
    (sound : ∀ u, receipt u → ∀ w : Fin z.rank → F a.2.1,
      (algebraMap (F a.2.1) (AlgebraicClosure (F a.2.1)) ∘ w) ∈ target →
      (algebraMap (F a.2.1) (AlgebraicClosure (F a.2.1)) ∘ w) ∈ exception u)
    (off : ∀ y, holds id z.outside y → y ∈ target ∧ y ∉ exception t) :
    GeoInput J F cs f N a z.first z.children (z.diagram cs f N) m p := by
  refine rationalGeo J F cs f N a z.children (z.diagram cs f N) m p z.E z.G z.baseSlots z.q
    ?_ z.u z.layout z.pick ?_ ?_ (fun xs =>
      if h : xs.length = z.depth then
        orderedBase xs p.base p.point ∘ (h.symm ▸ z.lastSlots :
          PrefixSlots (baseIndex a.1) (pointIndex J a.1) xs.length ≃ Fin z.dim).symm
      else fun _ => 0) ?_
    target exception receipt t checked sound off
  · exact baseClosed_small z.baseSlots
      (rowFormula (layerCoeff F cs f N a.2.1) z.baseSlots a.2.2.1 a.2.2.2)
      (rowFormula (layerCoeff F cs f N a.2.1) z.baseSlots z.E z.G) z.q p.base p.point m
      (sourceRow J F cs f N a m p z.baseSlots)
  · exact fun i hi => ⟨z.child i hi,rfl,rfl⟩
  · exact fun _ _ => ⟨rfl,rfl⟩
  · intro xs hl _ ho
    have hx : xs.length = z.depth := by simpa [children] using hl
    have hh := orderedTop p.base p.point z.q (z.diagram cs f N) z.lastSlots rfl xs hx ho
    simp only [orderedCoord, dif_pos hx] at hh
    simp only [dif_pos hx]
    exact hh

#print axioms DiagramData.rationalInput
end Q473Plus.Effect.FiniteProof.Project19
