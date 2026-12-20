import Q473RootChartBranch
import TowerVol24IrreduciblePush

open TopologicalSpace
namespace Q473Plus.Cad

theorem tower_root_chart_push {X D I J : Type} [TopologicalSpace X]
    [TopologicalSpace D] [NoetherianSpace D]
    (ι : D → X) (emb : Topology.IsClosedEmbedding ι)
    {k : Type} [Field k] (Y : J → Type) [∀ i, TopologicalSpace (Y i)]
    (s : ∀ i, Setoid (Y i)) [∀ i, TopologicalSpace (Quotient (s i))]
    (t : ∀ i, Y i → k) (x : ∀ i, Quotient (s i) → k)
    (n : J → ℕ) (hn : ∀ i, 0 < n i)
    (power : ∀ i y, x i (Quotient.mk (s i) y) = t i y ^ n i)
    (hc : ∀ i, Continuous (Quotient.mk (s i)))
    (ht : ∀ i, IsIrreducible {y | t i y = 0})
    (j : ∀ i, Quotient (s i) → D)
    (hj : ∀ i, ContinuousOn (j i) {z | x i z = 0})
    (ho : ∀ i, IsOpen (j i '' {z | x i z = 0}))
    (atlas : ∀ p : D, ∃ i y, t i y = 0 ∧ j i (Quotient.mk (s i) y) = p)
    (marked : Finset (irreducibleComponents D))
    (U : I → Set X) (op : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, x ∈ U i)
    {R : X → Type} [∀ x, CommRing (R x)] (f : I → ∀ x, R x)
    (reg : ∀ i x, x ∈ U i → ∀ y : R x, f i x * y = 0 → y = 0)
    (off : ∀ i x, x ∈ U i → x ∉ Set.range ι → IsUnit (f i x))
    (glue : ∀ i j x, x ∈ U i → x ∈ U j →
      ∃ u : (R x)ˣ, f i x = ↑u * f j x) :
    let M := ι '' {x : D | ∃ c ∈ marked, x ∈ c.val}
    let N := ι '' {x : D | ∃ c : irreducibleComponents D, c ∉ marked ∧ x ∈ c.val}
    (∀ a, IsOpen (towerVol24Refined U M N a)) ∧
    (∀ x, ∃ a, x ∈ towerVol24Refined U M N a) ∧
    (∀ a x, x ∈ towerVol24Refined U M N a →
      ∀ y : R x, towerVol24Equation f a x * y = 0 → y = 0) ∧
    (∀ a b x, x ∈ towerVol24Refined U M N a → x ∈ towerVol24Refined U M N b →
      ∃ u : (R x)ˣ, towerVol24Equation f a x = ↑u * towerVol24Equation f b x) := by
  letI : Finite (irreducibleComponents D) :=
    (NoetherianSpace.finite_irreducibleComponents (α := D)).to_subtype
  have localIrred : ∀ p : D, ∃ W : Set D, IsOpen W ∧ IsIrreducible W ∧ p ∈ W := by
    intro p
    obtain ⟨i, y, hy, rfl⟩ := atlas p
    have h := Q473Plus.Volume.rootChart_coordinate_image (s i) (t i) (x i)
      (n i) (hn i) (power i) (hc i) (ht i)
    refine ⟨_, ho i, h.2.2.image (j i) (hj i), Quotient.mk (s i) y, ?_, rfl⟩
    rw [← h.2.1]
    exact ⟨y, hy, rfl⟩
  exact tower_vol24_irreducible_push ι emb
    (fun c : irreducibleComponents D => c.val)
    (fun c => isClosed_of_mem_irreducibleComponents _ c.property)
    id Function.injective_id (fun _ => rfl) localIrred
    (fun p => ⟨⟨irreducibleComponent p, irreducibleComponent_mem_irreducibleComponents p⟩,
      mem_irreducibleComponent⟩)
    marked U op cover f reg off glue

end Q473Plus.Cad
