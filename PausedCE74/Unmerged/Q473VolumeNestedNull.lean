import Q473VolumeCosetNull

open Filter Topology MeasureTheory
namespace Q473Plus.Cad

variable {G : Type} [Group G]

theorem volume_coset_fixed_preimage (H : Subgroup G) (g : G) :
    (fun a : G => (↑a : G ⧸ H)) ⁻¹' {x : G ⧸ H | g • x = x} =
      {a : G | a⁻¹ * g * a ∈ H} := by
  ext a
  change (↑(g * a) : G ⧸ H) = ↑a ↔ a⁻¹ * g * a ∈ H
  rw [eq_comm, QuotientGroup.eq, mul_assoc]

open scoped Classical in
theorem volume_nested_null (T : ℕ → Subgroup G) (anti : Antitone T)
    [MeasurableSpace (G ⧸ (⨅ n, T n))]
    [∀ n, Fintype (G ⧸ T n)]
    (μ : Measure (G ⧸ (⨅ n, T n))) [IsProbabilityMeasure μ]
    (inv : ∀ (g : G) (A : Set (G ⧸ (⨅ n, T n))), MeasurableSet A →
      μ ((fun x : G ⧸ (⨅ n, T n) => g • x) ⁻¹' A) = μ A)
    (meas : ∀ n d, MeasurableSet {x | volumeCosetMap (iInf_le T n) x = d})
    (γ : G) (k : ℕ)
    (null : μ {x : G ⧸ (⨅ n, T n) | (γ ^ k) • x = x} = 0) :
    Tendsto (fun n =>
      ((Finset.univ.filter fun d : G ⧸ T n => (γ ^ k) • d = d).card : ℝ) /
        Fintype.card (G ⧸ T n)) atTop (𝓝 0) := by
  exact volume_coset_null (⨅ n, T n) T anti (iInf_le T)
    (fun _ h => Subgroup.mem_iInf.mpr h) μ inv meas γ k null

end Q473Plus.Cad
