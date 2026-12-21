import Q473VolumeCosetVariationPowers
import Q473VolumeChartAtlasRays
open MeasureTheory Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

theorem volume_coset_fixed_sheet_limit {Γ₀ : Type} [Group Γ₀]
    [TopologicalSpace Γ₀] [IsTopologicalGroup Γ₀]
    (N : ℕ → Subgroup Γ₀) [∀ n, Fintype (Γ₀ ⧸ N n)]
    (anti : Antitone N) (ho : ∀ n, IsOpen (N n : Set Γ₀))
    [MeasurableSpace (Γ₀ ⧸ (⨅ n, N n))]
    [OpensMeasurableSpace (Γ₀ ⧸ (⨅ n, N n))]
    (μ : Measure (Γ₀ ⧸ (⨅ n, N n))) [IsProbabilityMeasure μ]
    (inv : ∀ (g : Γ₀) (A : Set (Γ₀ ⧸ (⨅ n, N n))), MeasurableSet A →
      μ ((fun x => g • x) ⁻¹' A) = μ A)
    (g : Γ₀) (k : ℕ) (zero : μ {x | (g ^ k) • x = x} = 0) :
    Tendsto (fun n => ((fixedSheets (MulAction.toPermHom Γ₀ (Γ₀ ⧸ N n) g) k).card : ℝ) /
      Fintype.card (Γ₀ ⧸ N n)) atTop (𝓝 0) := by
  have meas : ∀ n (d : Γ₀ ⧸ N n),
      MeasurableSet {x | volumeCosetProjection (iInf_le N n) x = d} := by
    intro n d
    exact (volume_coset_open_preimage (iInf_le N n) (ho n) {d}).measurableSet
  apply (volume_coset_ratio_limit N anti μ inv meas (g ^ k) zero).congr'
  filter_upwards with n
  let F := fixedSheets (MulAction.toPermHom Γ₀ (Γ₀ ⧸ N n) g) k
  have mem (d : Γ₀ ⧸ N n) : d ∈ F ↔ (g ^ k) • d = d := by
    simp only [F, fixedSheets, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← map_pow]
    exact Iff.rfl
  let E : {d : Γ₀ ⧸ N n // (g ^ k) • d = d} ≃ ↥F :=
    { toFun := fun x => ⟨x.val, (mem x.val).mpr x.property⟩
      invFun := fun x => ⟨x.val, (mem x.val).mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact congrArg (fun a : ℕ => (a : ℝ) / Fintype.card (Γ₀ ⧸ N n))
    ((Fintype.card_congr E).trans (Fintype.card_coe F))
#print axioms volume_coset_fixed_sheet_limit
end Q473Plus.Cad
