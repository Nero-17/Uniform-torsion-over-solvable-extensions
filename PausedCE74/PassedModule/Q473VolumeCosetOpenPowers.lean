import Q473VolumeCosetRatioLimit
import Q473VolumeCosetOpenProjection

open MeasureTheory Filter Topology
open scoped Classical
namespace Q473Plus.Cad

theorem volume_coset_open_powers {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : ℕ → Subgroup G) (down : Antitone H)
    (ho : ∀ n, IsOpen (H n : Set G)) [∀ n, Fintype (G ⧸ H n)]
    [MeasurableSpace (G ⧸ (⨅ n, H n))] [OpensMeasurableSpace (G ⧸ (⨅ n, H n))]
    (μ : Measure (G ⧸ (⨅ n, H n))) [IsProbabilityMeasure μ]
    (inv : ∀ (g : G) (A : Set (G ⧸ (⨅ n, H n))), MeasurableSet A →
      μ ((fun x => g • x) ⁻¹' A) = μ A)
    (γ : G) (B : ℕ) (zero : ∀ k : ℕ, 0 < k → k ≤ B → γ ^ k ≠ 1 →
      μ {x | (γ ^ k) • x = x} = 0) :
    (∀ k : ℕ, 0 < k → k ≤ B → γ ^ k ≠ 1 →
      Tendsto (fun n => (Fintype.card {d : G ⧸ H n // (γ ^ k) • d = d} : ℝ) /
        Fintype.card (G ⧸ H n)) atTop (𝓝 0)) ∧
    Tendsto (fun n => ∑ k ∈ (Finset.Icc 1 B).filter (fun k => γ ^ k ≠ 1),
      (Fintype.card {d : G ⧸ H n // (γ ^ k) • d = d} : ℝ) /
        Fintype.card (G ⧸ H n)) atTop (𝓝 0) := by
  have meas : ∀ n (d : G ⧸ H n),
      MeasurableSet {x | volumeCosetProjection (iInf_le H n) x = d} := by
    intro n d
    exact (volume_coset_open_preimage (iInf_le H n) (ho n) {d}).measurableSet
  exact ⟨fun k hk hb hn => volume_coset_ratio_limit H down μ inv meas (γ ^ k)
    (zero k hk hb hn), volume_coset_powers_limit H down μ inv meas γ B zero⟩

end Q473Plus.Cad