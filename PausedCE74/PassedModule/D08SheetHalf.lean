import Q473VolumeActualGenericLength
import Q473VolumeAllDegrees
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad
open Fin.CommRing in
theorem d08_sheet_half {J P ι : Type} [Group P] [Fintype J]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (ρ : J → P) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, J → Equiv.Perm (D n))
    (null : ∀ i k, ρ i ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i x, NeZero (e n i x)]
    (E : ∀ n i, (Σ x, Fin (e n i x) × Fin (deg n i x)) ≃ D n)
    (step : ∀ n i x j k, σ n i (E n i ⟨x,j,k⟩) = E n i ⟨x,j+1,k⟩)
    (r : ℕ) (intersection : J → ℝ)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (Y : ℕ → ∀ j, Resolution ι j) {cL : ℝ} (hc : 0 < cL)
    (lower : ∀ n, (Fintype.card (D n) : ℝ) * cL -
      (r + 1 : ℝ) * ∑ i, intersection i * ((∑ y ∈ discMarked (ρ i) (eps i) (e n i), e n i y * deg n i y : ℕ) : ℝ) ≤
      sInf {t : ℝ | ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
          finrank ℂ (Y n (m k)).regular ≤ t}) :
    0 < cL / 2 ∧ ∀ᶠ n in atTop, ENNReal.ofReal (cL / 2) ≤
      limsup (fun j : ℕ => ENNReal.ofReal
        (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular /
          (Fintype.card (D n) : ℝ))) atTop := by
  obtain ⟨eq, mass, _⟩ := volume_actual_generic_length ρ eps pos σ null e deg E step
  let rank := fun n i => ∑ y ∈ discMarked (ρ i) (eps i) (e n i), e n i y * deg n i y
  have small (i : J) : Tendsto (fun n => (rank n i : ℝ) / Fintype.card (D n))
      atTop (𝓝 0) := by
    apply (mass i).congr'
    exact Filter.Eventually.of_forall fun n => by simp only [rank, eq n i]
  have tend : Tendsto (fun n => ∑ i, intersection i * ((rank n i : ℝ) /
      Fintype.card (D n))) atTop (𝓝 (∑ i, intersection i * (0 : ℝ))) :=
    tendsto_finsetSum _ fun i _ => (small i).const_mul (intersection i)
  simp only [mul_zero, Finset.sum_const_zero] at tend
  have costLimit : Tendsto (fun n => ((r + 1 : ℝ) * ∑ i, intersection i * rank n i) /
      Fintype.card (D n)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, Finset.sum_div, mul_zero] using tend.const_mul (r + 1 : ℝ)
  refine ⟨half_pos hc, ?_⟩
  filter_upwards [costLimit.eventually (gt_mem_nhds (half_pos hc))] with n hn
  have hd : 0 < (Fintype.card (D n) : ℝ) := by positivity
  have cost := (div_lt_iff₀ hd).mp hn

  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (peak_le_full_limsup hm
    (fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (Y n (m k)).regular)
    (fun j : ℕ => ((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular)
    (fun k => by positivity) (fun _ => le_rfl) _ hd)
  apply (le_div_iff₀ hd).mpr
  exact le_trans (by linarith only [cost]) (lower n)

end Q473Plus.Cad
