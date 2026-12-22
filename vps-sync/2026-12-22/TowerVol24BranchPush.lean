import TowerVol24BranchSplit
import TowerVol24BranchLocal

namespace Q473Plus.Cad

theorem tower_vol24_branch_push {X D C I : Type} [TopologicalSpace X]
    [TopologicalSpace D] [Finite C] (ι : D → X) (emb : Topology.IsClosedEmbedding ι)
    (branch : C → Set D) (closed : ∀ c, IsClosed (branch c))
    (chart : ∀ x : D, ∃ W : Set D, IsOpen W ∧ x ∈ W ∧
      ∃! c : C, ∃ y ∈ W, y ∈ branch c)
    (total : ∀ x : D, ∃ c, x ∈ branch c) (marked : Finset C)
    (U : I → Set X) (op : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, x ∈ U i)
    {R : X → Type} [∀ x, CommRing (R x)] (f : I → ∀ x, R x)
    (reg : ∀ i x, x ∈ U i → ∀ y : R x, f i x * y = 0 → y = 0)
    (off : ∀ i x, x ∈ U i → x ∉ Set.range ι → IsUnit (f i x))
    (glue : ∀ i j x, x ∈ U i → x ∈ U j →
      ∃ u : (R x)ˣ, f i x = ↑u * f j x) :
    let M := ι '' {x : D | ∃ c ∈ marked, x ∈ branch c}
    let N := ι '' {x : D | ∃ c : C, c ∉ marked ∧ x ∈ branch c}
    (∀ a, IsOpen (towerVol24Refined U M N a)) ∧
    (∀ x, ∃ a, x ∈ towerVol24Refined U M N a) ∧
    (∀ a x, x ∈ towerVol24Refined U M N a →
      ∀ y : R x, towerVol24Equation f a x * y = 0 → y = 0) ∧
    (∀ a b x, x ∈ towerVol24Refined U M N a → x ∈ towerVol24Refined U M N b →
      ∃ u : (R x)ˣ, towerVol24Equation f a x = ↑u * towerVol24Equation f b x) := by
  intro M N
  obtain ⟨cm, cn, _, apart, all⟩ :=
    tower_vol24_branch_split branch closed chart total marked
  refine tower_vol24_branch_local U op cover M N (emb.isClosedMap _ cm.isClosed)
    (emb.isClosedMap _ cn.isClosed) ?_ f reg ?_ glue
  · apply Set.disjoint_left.mpr
    rintro x ⟨y, hy, rfl⟩ ⟨z, hz, he⟩
    exact Set.disjoint_left.mp apart hy (emb.injective he ▸ hz)
  · intro i x hi hm hn
    apply off i x hi
    rintro ⟨y, rfl⟩
    have hy := Set.ext_iff.mp all y
    rcases hy.mpr (Set.mem_univ y) with h | h
    · exact hm ⟨y, h, rfl⟩
    · exact hn ⟨y, h, rfl⟩

#print axioms tower_vol24_branch_push
end Q473Plus.Cad
