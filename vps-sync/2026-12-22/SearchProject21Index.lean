import CommonWide
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19
open scoped Classical
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)

def widePoint (a : wideNode J D) (base : baseIndex a.1 → F a.2.1)
    (x : pointIndex J a.1 → F a.2.1) : Prop :=
  satisfies (a.2.2.1.map (decodeEquation (layerCoeff F cs f N a.2.1)))
    (a.2.2.2.map (decodeEquation (layerCoeff F cs f N a.2.1))) (Sum.elim base x)

theorem wideIndex (a : wideNode J D) (m : ℕ) (h : wideOccurs J F cs f N a m) :
    ∃ (base : baseIndex a.1 → F a.2.1) (point : ℕ → pointIndex J a.1 → F a.2.1),
      Set.InjOn point (↑(Finset.range m) : Set ℕ) ∧
      ∀ j < m, widePoint J F cs f N a base (point j) := by
  obtain ⟨base,s,rfl,hs⟩ := h
  let e : Fin s.card ≃ ↥s :=
    (Fintype.equivFinOfCardEq (show Fintype.card ↥s = s.card by simp)).symm
  let pt : ℕ → pointIndex J a.1 → F a.2.1 :=
    fun j => if hj : j < s.card then (e ⟨j,hj⟩).val else 0
  refine ⟨base,pt,?_,?_⟩
  · intro i hi j hj hij
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    simp only [pt,dif_pos hi',dif_pos hj'] at hij
    exact congrArg Fin.val (e.injective (Subtype.ext hij))
  · intro j hj
    simp only [pt,dif_pos hj]
    exact hs _ (e ⟨j,hj⟩).property

theorem wideImage (a : wideNode J D) (s : Finset ℕ)
    (base : baseIndex a.1 → F a.2.1) (point : ℕ → pointIndex J a.1 → F a.2.1)
    (inj : Set.InjOn point (↑s : Set ℕ))
    (sat : ∀ j ∈ s, widePoint J F cs f N a base (point j)) :
    wideOccurs J F cs f N a s.card := by
  refine ⟨base,s.image point,(Finset.card_image_of_injOn inj).symm,?_⟩
  intro x hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  exact sat j hj

#print axioms wideIndex
#print axioms wideImage
end Q473Plus.Effect.FiniteProof.Project19
