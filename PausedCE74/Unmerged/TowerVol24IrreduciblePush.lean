import TowerVol24BranchPush
import Q473Plus.Volume.Branches

open TopologicalSpace
namespace Q473Plus.Cad

theorem tower_vol24_irreducible_push {X D C I : Type} [TopologicalSpace X]
    [TopologicalSpace D] [Finite C] (ι : D → X) (emb : Topology.IsClosedEmbedding ι)
    (branch : C → Set D) (closed : ∀ c, IsClosed (branch c))
    (component : C → irreducibleComponents D)
    (inj : Function.Injective component)
    (eq : ∀ c, branch c = (component c).val)
    (localIrred : ∀ x : D, ∃ W : Set D, IsOpen W ∧ IsIrreducible W ∧ x ∈ W)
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
  have chart : ∀ x : D, ∃ W : Set D, IsOpen W ∧ x ∈ W ∧
      ∃! c : C, ∃ y ∈ W, y ∈ branch c := by
    intro x
    obtain ⟨W, ho, hu, hx⟩ := localIrred x
    obtain ⟨c, hc⟩ := total x
    refine ⟨W, ho, hx, c, ⟨x, hx, hc⟩, ?_⟩
    rintro d ⟨y, hy, hd⟩
    rw [eq c] at hc
    rw [eq d] at hd
    apply inj
    apply Subtype.ext
    exact (Q473Plus.Volume.component_eq_of_irreducible_neighbourhood ho hu hy
      (component d) hd).trans
      (Q473Plus.Volume.component_eq_of_irreducible_neighbourhood ho hu hx
        (component c) hc).symm
  exact tower_vol24_branch_push ι emb branch closed chart total marked U op cover f reg off glue

end Q473Plus.Cad
