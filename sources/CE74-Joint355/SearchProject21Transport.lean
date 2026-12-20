import SearchProject21WideCoordinates

namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query
open scoped Classical
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)



variable {K : Type} [Field K]

def transportPoint (a b : wideNode J D)
    (idx : pointIndex J b.1 ≃ pointIndex J a.1)
    (e : F a.2.1 →+* F b.2.1) :
    (pointIndex J a.1 → F a.2.1) ↪ (pointIndex J b.1 → F b.2.1) where
  toFun x i := e (x (idx i))
  inj' := by
    intro x y h
    funext j
    obtain ⟨i,rfl⟩ := idx.surjective j
    exact e.injective (congrFun h i)

theorem imageInput (a : wideNode J D) (m : ℕ) (h : wideOccurs J F cs f N a m) :
    Nonempty (ImageCoordinates J F cs f N a (Finset.range m)) := by
  obtain ⟨base,point,inj,sat⟩ := wideIndex J F cs f N a m h
  exact ⟨⟨base,point,inj,fun j hj => sat j (Finset.mem_range.mp hj)⟩⟩

#print axioms transportPoint
#print axioms imageInput
end Q473Plus.Effect.FiniteProof.Project19
