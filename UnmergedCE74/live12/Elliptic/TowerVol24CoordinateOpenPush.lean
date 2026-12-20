import Q473RootCoordinatePrime
import TowerVol24IrreduciblePush

open TopologicalSpace Q473Plus.Volume
namespace Q473Plus.Cad

theorem tower_vol24_coordinate_open_push {X D I : Type} [TopologicalSpace X]
    [TopologicalSpace D] [NoetherianSpace D]
    (ι : D → X) (emb : Topology.IsClosedEmbedding ι)
    {k : Type} [Field k] {J : Type} (σ : J → Type) (coord : ∀ i, σ i)
    (j : ∀ i, PrimeSpectrum (MvPolynomial (σ i) k) → D)
    (hj : ∀ i, ContinuousOn (j i) {y | MvPolynomial.X (coord i) ∈ y.asIdeal})
    (ho : ∀ i, IsOpen (j i '' {y | MvPolynomial.X (coord i) ∈ y.asIdeal}))
    (atlas : ∀ p : D, ∃ i : J, ∃ y : PrimeSpectrum (MvPolynomial (σ i) k),
      MvPolynomial.X (coord i) ∈ y.asIdeal ∧ j i y = p)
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
    obtain ⟨i, y, hy, he⟩ := atlas p
    exact ⟨_, ho i, (root_coordinate_hyperplane (k := k) (coord i)).image (j i) (hj i),
      ⟨y, hy, he⟩⟩
  have total : ∀ p : D, ∃ c : irreducibleComponents D, p ∈ c.val := by
    intro p
    exact ⟨⟨irreducibleComponent p, irreducibleComponent_mem_irreducibleComponents p⟩,
      mem_irreducibleComponent⟩
  exact tower_vol24_irreducible_push ι emb (fun c : irreducibleComponents D => c.val)
    (fun c => isClosed_of_mem_irreducibleComponents _ c.property)
    id Function.injective_id (fun _ => rfl) chart total marked U op cover f reg off glue

end Q473Plus.Cad

