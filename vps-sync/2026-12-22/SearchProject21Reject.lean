import SearchProject21WideCoordinates

namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query
open scoped Classical
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)



variable {K : Type} [Field K]
theorem rejectImage (a : wideNode J D) (m : ℕ)
    (p : ImageCoordinates J F cs f N a (Finset.range m))
    (d : Diagram K)
    (row : ∀ xs : List ℕ, ℕ → Fin (d.rows xs.length).width → AlgebraicClosure K)
    (xs : List ℕ) (b : wideNode J D) (base : baseIndex b.1 → F b.2.1)
    (move : (pointIndex J a.1 → F a.2.1) ↪ (pointIndex J b.1 → F b.2.1))
    (mapOK : ∀ j < m, widePoint J F cs f N a p.base (p.point j) →
      holds id (d.rows xs.length).child (row xs j) →
      widePoint J F cs f N b base (move (p.point j))) :
    Nonempty (ImageCoordinates J F cs f N b (d.reject m row xs)) := by
  refine ⟨⟨base,fun j => move (p.point j),?_,?_⟩⟩
  · intro i hi j hj hij
    change i ∈ d.reject m row xs at hi
    change j ∈ d.reject m row xs at hj
    unfold Diagram.reject at hi hj
    exact p.inj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 (move.injective hij)
  · intro j hj
    unfold Diagram.reject at hj
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hj
    exact mapOK j (Finset.mem_range.mp hm) (p.sat j hm) hc

#print axioms rejectImage
end Q473Plus.Effect.FiniteProof.Project19
