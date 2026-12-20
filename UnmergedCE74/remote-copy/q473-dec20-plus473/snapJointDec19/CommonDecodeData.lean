import CommonCutTrace
import SearchProject21With
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19
variable {I : Type} (J : I → Type) [Encodable I] {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Encodable (F n)]
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))

def rejectData (a : wideNode J D) : DiagramData J F a := by
  let row := defaultRow J eB eX a
  let e := (Equiv.sumCongr (eB a.1)
    ((Equiv.prodCongr (Equiv.refl (Fin 0)) (eX a.1)).trans finProdFinEquiv)).trans finSumFinEquiv
  exact ⟨[],[],_,(Equiv.sumCongr (eB a.1) (eX a.1)).trans finSumFinEquiv,
    fun _ => .atom (.zero (.coeff 1)),fun i => (row i).u,fun i => (row i).width,
    fun i => (row i).layout,fun i => (row i).pick,0,_,0,e,
    .atom (.zero (.coeff 1)),.atom (.zero (.coeff 1))⟩

def decodeData (a : wideNode J D) (code : ℕ) : DiagramData J F a :=
  (decodeAtlasData J F eB eX a code).getD (rejectData J F eB eX a)

theorem decodeData_spec (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (a : wideNode J D) (z : DiagramData J F a)
    (valid : (z.diagram cs f N).tests.Valid z.children.length) :
    let w := decodeData J F eB eX a (encodeAtlasData J F eB eX a z)
    w.first = z.first ∧ w.children = z.children ∧
    (⟨w.rank,w.outside⟩ : CutResult (F a.2.1)) = ⟨z.rank,z.outside⟩ ∧
    (w.diagram cs f N).tests.Valid w.children.length := by
  unfold decodeData
  rw [atlasDecode]
  let fb := defaultRow J eB eX a
  change (z.cut.expand fb).first = z.first ∧ (z.cut.expand fb).children = z.children ∧
    (⟨z.rank,z.outside⟩ : CutResult (F a.2.1)) = ⟨z.rank,z.outside⟩ ∧
    ((z.cut.expand fb).diagram cs f N).tests.Valid (z.cut.expand fb).children.length
  refine ⟨rfl,z.cut_expand_children fb,rfl,?_⟩
  rw [z.cut_expand_children fb]
  have len : z.children.length = z.depth := by simp [DiagramData.children]
  rw [len] at valid ⊢
  exact (z.cut_expand_valid cs f N fb).mpr valid
#print axioms decodeData_spec
end Q473Plus.Effect.FiniteProof.Project19
