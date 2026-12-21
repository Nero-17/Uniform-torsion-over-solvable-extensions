import Q473VolumeCosetVariationPowers
open MeasureTheory Filter Topology
open scoped Classical
namespace Q473Plus.Cad

theorem volume_coset_loop_powers {G P LoopGroup : Type} [Group G] [Group P] [Group LoopGroup]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (H : ℕ → Subgroup G) (down : Antitone H)
    (ho : ∀ n, IsOpen (H n : Set G)) [∀ n, Fintype (G ⧸ H n)]
    [MeasurableSpace (G ⧸ (⨅ n, H n))]
    [OpensMeasurableSpace (G ⧸ (⨅ n, H n))]
    (μ : Measure (G ⧸ (⨅ n, H n))) [IsProbabilityMeasure μ]
    (inv : ∀ (g : G) (A : Set (G ⧸ (⨅ n, H n))), MeasurableSet A →
      μ ((fun x => g • x) ⁻¹' A) = μ A)
    (ι : LoopGroup →* G) (ρ : LoopGroup →* P) (γ : LoopGroup) (B : ℕ)
    (zero : ∀ δ : LoopGroup, ρ δ ≠ 1 → μ {x | ι δ • x = x} = 0) :
    Tendsto (fun n =>
      ∑ k ∈ (Finset.Icc 1 B).filter (fun k => (ρ γ) ^ k ≠ 1),
        (Fintype.card {d : G ⧸ H n // ((ι γ) ^ k) • d = d} : ℝ) /
          Fintype.card (G ⧸ H n)) atTop (𝓝 0) := by
  refine volume_coset_variation_powers H down ho μ inv ι ρ γ B ?_
  intro k _ _ hk
  have hp : ρ (γ ^ k) ≠ 1 := by rw [map_pow]; exact hk
  simpa only [map_pow] using zero (γ ^ k) hp
#print axioms volume_coset_loop_powers
end Q473Plus.Cad
