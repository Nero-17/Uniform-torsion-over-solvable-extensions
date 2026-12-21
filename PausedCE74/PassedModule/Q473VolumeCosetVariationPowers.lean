import Q473VolumeCosetOpenPowers
open MeasureTheory Filter Topology
open scoped Classical
namespace Q473Plus.Cad

theorem volume_coset_variation_powers {G P LoopGroup : Type} [Group G] [Group P] [Group LoopGroup]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (H : ℕ → Subgroup G) (down : Antitone H)
    (ho : ∀ n, IsOpen (H n : Set G)) [∀ n, Fintype (G ⧸ H n)]
    [MeasurableSpace (G ⧸ (⨅ n, H n))]
    [OpensMeasurableSpace (G ⧸ (⨅ n, H n))]
    (μ : Measure (G ⧸ (⨅ n, H n))) [IsProbabilityMeasure μ]
    (inv : ∀ (g : G) (A : Set (G ⧸ (⨅ n, H n))), MeasurableSet A →
      μ ((fun x => g • x) ⁻¹' A) = μ A)
    (ι : LoopGroup →* G) (ρ : LoopGroup →* P) (γ : LoopGroup) (B : ℕ)
    (zero : ∀ k : ℕ, 0 < k → k ≤ B → (ρ γ) ^ k ≠ 1 →
      μ {x | ((ι γ) ^ k) • x = x} = 0) :
    Tendsto (fun n =>
      ∑ k ∈ (Finset.Icc 1 B).filter (fun k => (ρ γ) ^ k ≠ 1),
        (Fintype.card {d : G ⧸ H n // ((ι γ) ^ k) • d = d} : ℝ) /
          Fintype.card (G ⧸ H n)) atTop (𝓝 0) := by
  have meas : ∀ n (d : G ⧸ H n),
      MeasurableSet {x | volumeCosetProjection (iInf_le H n) x = d} := by
    intro n d
    exact (volume_coset_open_preimage (iInf_le H n) (ho n) {d}).measurableSet
  simpa using tendsto_finsetSum
    ((Finset.Icc 1 B).filter (fun k => (ρ γ) ^ k ≠ 1))
    (fun k hk => volume_coset_ratio_limit H down μ inv meas ((ι γ) ^ k)
      (zero k (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2 (Finset.mem_filter.mp hk).2))

end Q473Plus.Cad

