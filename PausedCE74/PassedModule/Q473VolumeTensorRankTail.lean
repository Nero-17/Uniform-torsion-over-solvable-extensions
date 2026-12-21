import Q473VolumeTensorRankLoss
import Q473VolumeAllDegrees
open Filter Topology AlgebraicGeometry Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 4000000

open scoped Classical
open Fin.CommRing in
theorem volume_tensor_rank_tail {ι I : Type} [Fintype ι]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {P : Type} [Group P]
    (ρ : ι → P) (eps : ι → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, ι → Equiv.Perm (D n))
    (null : ∀ i k, ρ i ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    {Comp : ℕ → ι → Type} [∀ n i, Fintype (Comp n i)]
    (e : ∀ n i, Comp n i → ℕ) [∀ n i x, NeZero (e n i x)]
    {R : ℕ → ι → Type} {K : ι → Type} [∀ n i, CommRing (R n i)] [∀ i, Field (K i)]
    [∀ n i, Algebra (R n i) (K i)] [∀ n i, Algebra (R n i) ℂ]
    {M U : ∀ n i, Comp n i → Type}
    [∀ n i c, CommRing (M n i c)] [∀ n i c, Algebra (R n i) (M n i c)]
    [∀ n i c, AddCommGroup (U n i c)] [∀ n i c, Module (K i) (U n i c)]
    
    [∀ n i c, Fintype (TensorProduct (R n i) ℂ (M n i c) →ₐ[ℂ] ℂ)] [∀ n i c, Module.Finite (R n i) (M n i c)]
    [∀ n i c, Module.Free (R n i) (M n i c)]
    (fgen : ∀ n i c, TensorProduct (R n i) (K i) (M n i c) ≃ₗ[K i] U n i c)
    [∀ n i c, IsReduced (TensorProduct (R n i) ℂ (M n i c))]
    (center : ∀ n i, D n → Σ c, (TensorProduct (R n i) ℂ (M n i c) →ₐ[ℂ] ℂ))
    (localChart : ∀ n i c (a : TensorProduct (R n i) ℂ (M n i c) →ₐ[ℂ] ℂ),
      Fin (e n i c) ≃ {s // center n i s = ⟨c,a⟩})
    (turn : ∀ n i c a j, σ n i (localChart n i c a j).val =
      (localChart n i c a (j+1)).val)
    {R₀ M₀ F₀ I₀ : ℕ → Type} {K₀ : Type} [Field K₀]
    [∀ n, CommRing (R₀ n)] [∀ n, Algebra (R₀ n) K₀] [∀ n, Algebra (R₀ n) ℂ]
    [∀ n, AddCommGroup (M₀ n)] [∀ n, Module (R₀ n) (M₀ n)]
    [∀ n, AddCommGroup (F₀ n)] [∀ n, Module K₀ (F₀ n)] [∀ n, Fintype (I₀ n)]
    (frame : ∀ n, Module.Basis (I₀ n) (R₀ n) (M₀ n))
    (coverGen : ∀ n, TensorProduct (R₀ n) K₀ (M₀ n) ≃ₗ[K₀] F₀ n)
    (coverPt : ∀ n, TensorProduct (R₀ n) ℂ (M₀ n) ≃ₗ[ℂ] (D n → ℂ))
    (intersection : ι → ℝ) (r : ℕ) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop)
    {m : ℕ → ℕ → ℕ} (hm : ∀ n, Tendsto (m n) atTop atTop)
    (Y : ℕ → ∀ j, Resolution I j) {b cL : ℝ} (hb : b < cL)
    (N : ℕ) (lower : ∀ n ≥ N, (finrank K₀ (F₀ n) : ℝ) * cL -
      (r + 1 : ℝ) * ∑ i, intersection i * ((∑ y ∈ discMarked (ρ i) (eps i) (e n i),
        e n i y * finrank (K i) (U n i y) : ℕ) : ℝ) ≤
      sInf {t : ℝ | ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m n k : ℝ)^(r+1) *
          finrank ℂ (Y n (m n k)).regular ≤ t}) :
    ENNReal.ofReal b ≤ liminf (fun l : ℕ => limsup (fun j : ℕ => ENNReal.ofReal
      (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y (ψ l) j).regular /
        (finrank K₀ (F₀ (ψ l)) : ℝ))) atTop) atTop := by
  obtain ⟨same, loss⟩ := volume_tensor_rank_loss (Comp := Comp) (R := R) (K := K)
    (M := M) (U := U) ρ eps pos σ null e fgen center localChart turn frame coverGen coverPt
    intersection r hψ
  have hconst : liminf (fun _ : ℕ => ENNReal.ofReal b) atTop = ENNReal.ofReal b := by simp
  rw [← hconst]
  refine liminf_le_liminf ?_
  filter_upwards [loss.eventually (gt_mem_nhds (sub_pos.mpr hb)), hψ.eventually (eventually_ge_atTop N)] with l hl hlN
  have hd : 0 < (finrank K₀ (F₀ (ψ l)) : ℝ) := by
    rw [same]
    positivity
  have cost := (div_lt_iff₀ hd).mp hl
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (peak_le_full_limsup (hm (ψ l))
    (fun k => ((r+1).factorial : ℝ) / (m (ψ l) k : ℝ)^(r+1) * finrank ℂ (Y (ψ l) (m (ψ l) k)).regular)
    (fun j : ℕ => ((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y (ψ l) j).regular)
    (fun k => by positivity) (fun _ => le_rfl) _ hd)
  apply (le_div_iff₀ hd).mpr
  exact le_trans (by linarith only [cost]) (lower (ψ l) hlN)

theorem volume_tensor_finite_prefix {v w : ℕ → ENNReal} {ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) (N : ℕ) (same : ∀ n ≥ N, v n = w n) :
    liminf (fun l => v (ψ l)) atTop = liminf (fun l => w (ψ l)) atTop := by
  have h : (fun l => v (ψ l)) =ᶠ[atTop] (fun l => w (ψ l)) := by
    filter_upwards [hψ.eventually (eventually_ge_atTop N)] with l hl
    exact same (ψ l) hl
  exact le_antisymm (liminf_le_liminf h.le) (liminf_le_liminf h.symm.le)

#print axioms volume_tensor_rank_tail
#print axioms volume_tensor_finite_prefix
end Q473Plus.Cad



