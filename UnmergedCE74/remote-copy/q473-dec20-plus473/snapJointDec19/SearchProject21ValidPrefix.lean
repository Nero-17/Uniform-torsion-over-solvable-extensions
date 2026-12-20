import SearchProject21Atlas
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

variable {I : Type} {J : I → Type} {D : ℕ}
    {F : ℕ → Type} [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ) {a : wideNode J D}

theorem DiagramData.valid_prefix (z w : DiagramData J F a)
    (hd : z.depth = w.depth) (hp : z.dim = w.dim) (hr : z.rank = w.rank)
    (hl : HEq z.lastSlots w.lastSlots) (hg : HEq z.graph w.graph)
    (ho : HEq z.outside w.outside)
    (hq : ∀ i ≤ z.depth, z.q i = w.q i)
    (hb : (z.diagram cs f N).base = (w.diagram cs f N).base)
    (hs : ∀ i < z.depth, (z.diagram cs f N).rows i = (w.diagram cs f N).rows i) :
    (z.diagram cs f N).tests.Valid z.depth ↔ (w.diagram cs f N).tests.Valid w.depth := by
  rw [← hd]
  simp only [Diagram.tests, imageTests, Tests.Valid]
  rw [hb]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [hs i hi]
  · clear hs hb
    rcases z with ⟨E,G,n,e,q,u,width,layout,pick,d,p,r,l,g,o⟩
    rcases w with ⟨E',G',n',e',q',u',width',layout',pick',d',p',r',l',g',o'⟩
    dsimp only at hd hp hr hl hg ho hq
    subst d' p' r'
    have h1 := eq_of_heq hl
    have h2 := eq_of_heq hg
    have h3 := eq_of_heq ho
    subst l' g' o'
    simp only [DiagramData.diagram, hq d le_rfl]

#print axioms DiagramData.valid_prefix
end Q473Plus.Effect.FiniteProof.Project19
