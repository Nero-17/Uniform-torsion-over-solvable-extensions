import Q473RootChartBranch
import TowerVol24IrreduciblePush

open TopologicalSpace Q473Plus.Volume
namespace Q473Plus.Cad

theorem tower_vol24_root_chart_push {X D I : Type} [TopologicalSpace X]
    [TopologicalSpace D] [NoetherianSpace D]
    (ι : D → X) (emb : Topology.IsClosedEmbedding ι)
    {k : Type} [Field k]
    {Y : D → Type} [∀ p, TopologicalSpace (Y p)]
    (s : ∀ p, Setoid (Y p)) [∀ p, TopologicalSpace (Quotient (s p))]
    (t : ∀ p, Y p → k) (x : ∀ p, Quotient (s p) → k)
    (n : D → ℕ) (hn : ∀ p, 0 < n p)
    (power : ∀ p y, x p (Quotient.mk (s p) y) = t p y ^ n p)
    (hc : ∀ p, Continuous (Quotient.mk (s p)))
    (ht : ∀ p, IsIrreducible {y | t p y = 0})
    (j : ∀ p, Quotient (s p) → D)
    (hj : ∀ p, ContinuousOn (j p) {z | x p z = 0})
    (ho : ∀ p, IsOpen (j p '' {z | x p z = 0}))
    (hp : ∀ p, p ∈ j p '' {z | x p z = 0})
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
  have chart : ∀ p : D, ∃ W : Set D, IsOpen W ∧ IsIrreducible W ∧ p ∈ W := by
    intro p
    have h := rootChart_coordinate_image (s p) (t p) (x p) (n p)
      (hn p) (power p) (hc p) (ht p)
    exact ⟨_, ho p, h.2.2.image (j p) (hj p), hp p⟩
  have total : ∀ p : D, ∃ c : irreducibleComponents D, p ∈ c.val := by
    intro p
    exact ⟨⟨irreducibleComponent p, irreducibleComponent_mem_irreducibleComponents p⟩,
      mem_irreducibleComponent⟩
  exact tower_vol24_irreducible_push ι emb (fun c : irreducibleComponents D => c.val)
    (fun c => isClosed_of_mem_irreducibleComponents _ c.property)
    id Function.injective_id (fun _ => rfl) chart total marked U op cover f reg off glue

end Q473Plus.Cad
