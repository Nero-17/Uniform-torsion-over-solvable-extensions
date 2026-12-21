import Mathlib
import Q473VolumeCosetProjection
import Q473VolumeCosetUniformMass
open MeasureTheory Filter Topology
open scoped Classical
namespace Q473Plus.Cad

theorem volume_coset_ratio_limit {G : Type} [Group G]
    (H : ℕ → Subgroup G) (down : Antitone H)
    [∀ n, Fintype (G ⧸ H n)] [MeasurableSpace (G ⧸ (⨅ n, H n))]
    (μ : Measure (G ⧸ (⨅ n, H n))) [IsProbabilityMeasure μ]
    (inv : ∀ (g : G) (A : Set (G ⧸ (⨅ n, H n))), MeasurableSet A →
      μ ((fun x => g • x) ⁻¹' A) = μ A)
    (meas : ∀ n (d : G ⧸ H n), MeasurableSet {x | volumeCosetProjection (iInf_le H n) x = d})
    (γ : G) (zero : μ {x | γ • x = x} = 0) :
    Tendsto (fun n => (Fintype.card {d : G ⧸ H n // γ • d = d} : ℝ) /
      Fintype.card (G ⧸ H n)) atTop (𝓝 0) := by
  let F := fun n => volumeCosetProjection (iInf_le H n) ⁻¹' {d : G ⧸ H n | γ • d = d}
  have hF : Antitone F ∧ (⋂ n, F n) = {x | γ • x = x} :=
    volume_coset_projection_fixed H down γ
  have hm : ∀ n, MeasurableSet (F n) := by
    intro n
    have he : F n = ⋃ d : {d : G ⧸ H n // γ • d = d},
        {x | volumeCosetProjection (iInf_le H n) x = d.val} := by
      ext x
      rw [Set.mem_iUnion]
      constructor
      · intro hx
        exact ⟨⟨_, hx⟩, rfl⟩
      · rintro ⟨d, hd⟩
        change volumeCosetProjection (iInf_le H n) x = d.val at hd
        change γ • volumeCosetProjection (iInf_le H n) x = volumeCosetProjection (iInf_le H n) x
        rw [hd]
        exact d.property
    rw [he]
    exact MeasurableSet.iUnion fun d => meas n d.val
  have h := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (hm n).nullMeasurableSet) hF.1 ⟨0, measure_ne_top μ _⟩
  rw [hF.2, zero] at h
  have hr := (ENNReal.continuousAt_toReal (by simp : (0 : ENNReal) ≠ ⊤)).tendsto.comp h
  rw [ENNReal.toReal_zero] at hr
  refine hr.congr' (Eventually.of_forall fun n => ?_)
  exact volume_coset_uniform_mass μ inv (H n) (volumeCosetProjection (iInf_le H n))
    (volume_coset_projection_equivariant (iInf_le H n)) (meas n) γ

theorem volume_coset_powers_limit {G : Type} [Group G]
    (H : ℕ → Subgroup G) (down : Antitone H)
    [∀ n, Fintype (G ⧸ H n)] [MeasurableSpace (G ⧸ (⨅ n, H n))]
    (μ : Measure (G ⧸ (⨅ n, H n))) [IsProbabilityMeasure μ]
    (inv : ∀ (g : G) (A : Set (G ⧸ (⨅ n, H n))), MeasurableSet A →
      μ ((fun x => g • x) ⁻¹' A) = μ A)
    (meas : ∀ n (d : G ⧸ H n), MeasurableSet {x | volumeCosetProjection (iInf_le H n) x = d})
    (γ : G) (B : ℕ) (zero : ∀ k : ℕ, 0 < k → k ≤ B → γ ^ k ≠ 1 →
      μ {x | (γ ^ k) • x = x} = 0) :
    Tendsto (fun n => ∑ k ∈ (Finset.Icc 1 B).filter (fun k => γ ^ k ≠ 1),
      (Fintype.card {d : G ⧸ H n // (γ ^ k) • d = d} : ℝ) /
        Fintype.card (G ⧸ H n)) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum ((Finset.Icc 1 B).filter (fun k => γ ^ k ≠ 1))
    (fun k hk => volume_coset_ratio_limit H down μ inv meas (γ ^ k)
      (zero k (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2 (Finset.mem_filter.mp hk).2))

end Q473Plus.Cad

