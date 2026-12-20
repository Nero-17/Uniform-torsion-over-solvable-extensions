import AtlasSeed23Prefix
import AtlasSeed23Rows
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19
variable {I : Type} {J : I → Type} {D : ℕ}
    {F : ℕ → Type} [∀ n, Field (F n)] {a : wideNode J D}
    (z : DiagramData J F a)
    (w : ℕ → ℕ)
    (slots : ∀ j, PrefixSlots (baseIndex a.1) (pointIndex J a.1) j ≃ Fin (w j))
    (chart : ∀ j, Query (F a.2.1) (Fin (w j)))
    (edge : ∀ j, Query (F a.2.1) (Fin (w (j+1)) ⊕ Fin (w j)))
    (n : ℕ) (top : Query (F a.2.1) (Fin (w n)))
    {m : ℕ} (g : Query (F a.2.1) (Fin m ⊕ Fin (w n)))
    (outside : Query (F a.2.1) (Fin m))

def orderedSeed23 : DiagramData J F a where
  E := z.E
  G := z.G
  n := z.n
  baseSlots := z.baseSlots
  q := seed23Prefix w slots chart edge top
  u := z.u
  width := z.width
  layout := z.layout
  pick := z.pick
  depth := n
  dim := w n
  rank := m
  lastSlots := slots n
  graph := g
  outside := outside

theorem orderedSeed23_table (cs : ∀ j, ℕ → F j)
    (f : ∀ j, F j →+* F (j+1)) (N : ℕ → ℕ) :
    let d := orderedSeed23 z w slots chart edge n top g outside
    d.children = (List.range n).map (fun i => (z.u i).node) ∧
    d.first = z.first ∧ d.outside = outside ∧
    ∀ x : Fin (w n) → AlgebraicClosure (F a.2.1),
      holds id (d.diagram cs f N).dom x ↔ holds id top x := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro x
  change holds id (rename (slots n) (seed23Prefix w slots chart edge top n)) x ↔ _
  rw [holds_rename,seed23Prefix,holds_rename]
  have h : (x ∘ slots n) ∘ (slots n).symm = x := by
    funext i
    simp
  rw [h]
  simp only [projectedQuery,Payload.GeometricFamily.Ranked.projectedCodes_zero,
    imageQuery,seed23Start,Function.update_self]

#print axioms orderedSeed23_table
end Q473Plus.Effect.FiniteProof.Project19
