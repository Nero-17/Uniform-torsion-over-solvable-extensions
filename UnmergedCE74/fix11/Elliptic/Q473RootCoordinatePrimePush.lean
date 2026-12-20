import Q473RootCoordinatePrime
import Q473RootChartPush

open TopologicalSpace
namespace Q473Plus.Cad

theorem tower_coordinate_prime_push {X D I J : Type} [TopologicalSpace X]
    [TopologicalSpace D] [NoetherianSpace D]
    (ι : D → X) (emb : Topology.IsClosedEmbedding ι)
    {k : Type} [Field k] (σ : J → Type) (coord : ∀ i, σ i)
    (s : ∀ i, Setoid (PrimeSpectrum (MvPolynomial (σ i) k))) [∀ i, TopologicalSpace (Quotient (s i))]
    (t : ∀ i, PrimeSpectrum (MvPolynomial (σ i) k) → k) (x : ∀ i, Quotient (s i) → k)
    (n : J → ℕ) (hn : ∀ i, 0 < n i)
    (power : ∀ i y, x i (Quotient.mk (s i) y) = t i y ^ n i)
    (hc : ∀ i, Continuous (Quotient.mk (s i)))
    (zeroEq : ∀ i y, t i y = 0 ↔ MvPolynomial.X (coord i) ∈ y.asIdeal)
    (j : ∀ i, Quotient (s i) → D)
    (hj : ∀ i, ContinuousOn (j i) {z | x i z = 0})
    (ho : ∀ i, IsOpen (j i '' {z | x i z = 0}))
    (atlas : ∀ p : D, ∃ i : J, ∃ y : PrimeSpectrum (MvPolynomial (σ i) k), MvPolynomial.X (coord i) ∈ y.asIdeal ∧ j i (Quotient.mk (s i) y) = p)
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
  have ht : ∀ i, IsIrreducible {y | t i y = 0} := fun i =>
    Q473Plus.Volume.root_coordinate_zero_set (coord i) (t i) (zeroEq i)
  refine tower_root_chart_push ι emb (fun i => PrimeSpectrum (MvPolynomial (σ i) k))
    s t x n hn power hc ht j hj ho ?_ marked U op cover f reg off glue
  intro p
  obtain ⟨i, y, hy, he⟩ := atlas p
  exact ⟨i, y, (zeroEq i y).mpr hy, he⟩

end Q473Plus.Cad

