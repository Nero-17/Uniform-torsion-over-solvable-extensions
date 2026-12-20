import SearchProject21DiagramCode
import SearchProject21Fallback
import SearchProject21CutValid
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19
variable {I : Type} (J : I → Type) [Encodable I] {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Encodable (F n)]
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))

def decodeAtlasData (a : wideNode J D) (t : ℕ) : Option (DiagramData J F a) :=
  letI := finiteDiagramCode J F eB eX a
  (Encodable.decode (α := FiniteDiagram J F a) t).map
    (fun z => z.expand (defaultRow J eB eX a))

def encodeAtlasData (a : wideNode J D) (z : DiagramData J F a) : ℕ :=
  letI := finiteDiagramCode J F eB eX a
  Encodable.encode z.cut

theorem atlasDecode (a : wideNode J D) (z : DiagramData J F a) :
    decodeAtlasData J F eB eX a (encodeAtlasData J F eB eX a z) =
      some (z.cut.expand (defaultRow J eB eX a)) := by
  simp only [decodeAtlasData,encodeAtlasData,Encodable.encodek,Option.map_some]

theorem atlasComplete (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (a : wideNode J D) (z : DiagramData J F a) :
    ∃ (t : ℕ) (w : DiagramData J F a), decodeAtlasData J F eB eX a t = some w ∧
      w.first = z.first ∧ w.children = z.children ∧
      ((w.diagram cs f N).tests.Valid z.children.length ↔
        (z.diagram cs f N).tests.Valid z.children.length) := by
  refine ⟨_,_,atlasDecode J F eB eX a z,rfl,z.cut_expand_children _,?_⟩
  have len : z.children.length = z.depth := by simp [DiagramData.children]
  rw [len]
  exact z.cut_expand_valid cs f N _

#print axioms atlasDecode
#print axioms atlasComplete
end Q473Plus.Effect.FiniteProof.Project19
