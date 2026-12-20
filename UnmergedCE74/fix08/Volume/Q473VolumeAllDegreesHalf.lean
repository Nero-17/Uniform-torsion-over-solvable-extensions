import Q473VolumeFactorialLoss
import Q473VolumeAllDegrees
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

theorem volume_all_degrees_half {J ι : Type} [Fintype J]
    (r : ℕ) (boundary : J → Polynomial ℝ) (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (boundary i).coeff r = intersection i)
    (rank : ℕ → J → ℕ) (error : ℕ → J → Polynomial ℝ)
    (small : ∀ n i, (error n i).degree < (r : WithBot ℕ))
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (mass : ∀ i, Tendsto (fun n => (rank n i : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (Y : ℕ → ∀ j, Resolution ι j) {cL : ℝ} (hc : 0 < cL)
    (lower : ∀ n, (Fintype.card (D n) : ℝ) * cL -
      (r + 1 : ℝ) * ∑ i, intersection i * rank n i ≤
      sInf {t : ℝ | ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
          finrank ℂ (Y n (m k)).regular ≤ t}) :
    0 < cL / 2 ∧ ∀ᶠ n in atTop, ENNReal.ofReal (cL / 2) ≤
      limsup (fun j : ℕ => ENNReal.ofReal
        (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular /
          (Fintype.card (D n) : ℝ))) atTop := by
  obtain ⟨eq, tend⟩ := volume_boundary_factorial_loss r boundary intersection lead rank
    error small (fun n => Fintype.card (D n)) mass
  refine ⟨half_pos hc, ?_⟩
  filter_upwards [tend.eventually (gt_mem_nhds (half_pos hc))] with n hn
  have hd : 0 < (Fintype.card (D n) : ℝ) := by positivity
  have cost := (div_lt_iff₀ hd).mp hn
  rw [eq n] at cost
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (peak_le_full_limsup hm
    (fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (Y n (m k)).regular)
    (fun j : ℕ => ((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular)
    (fun k => by positivity) (fun _ => le_rfl) _ hd)
  apply (le_div_iff₀ hd).mpr
  exact le_trans (by linarith only [cost]) (lower n)

#print axioms volume_all_degrees_half
end Q473Plus.Cad
