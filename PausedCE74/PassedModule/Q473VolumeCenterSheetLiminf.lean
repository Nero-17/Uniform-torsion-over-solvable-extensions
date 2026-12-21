import E08SheetLiminf
import Q473VolumeDiscCenterMass
import Q473VolumeFrequentSectionTail
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad
open Fin.CommRing in
theorem volume_center_sheet_liminf {J P ι : Type} [Group P] [Fintype J]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (ρ : J → P) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, J → Equiv.Perm (D n))
    (null : ∀ i k, ρ i ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i x, NeZero (e n i x)]
    {Points : ∀ n i, C n i → Type} [∀ n i c, Fintype (Points n i c)]
    (center : ∀ n i, D n → Σ c, Points n i c)
    (disc : ∀ n i c (p : Points n i c), Fin (e n i c) ≃ {s // center n i s = ⟨c,p⟩})
    (count : ∀ n i c, Fintype.card (Points n i c) = deg n i c)
    (turn : ∀ n i c p j, σ n i (disc n i c p j).val = (disc n i c p (j+1)).val)
    (r : ℕ) (intersection : J → ℝ)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (Y : ℕ → ∀ j, Resolution ι j) {cL : ℝ} (hc : 0 < cL)
    (lower : ∀ n, (Fintype.card (D n) : ℝ) * cL -
      (r + 1 : ℝ) * ∑ i, intersection i * ((∑ y ∈ discMarked (ρ i) (eps i) (e n i), e n i y * deg n i y : ℕ) : ℝ) ≤
      sInf {t : ℝ | ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
          finrank ℂ (Y n (m k)).regular ≤ t}) :
    0 < liminf (fun n => limsup (fun j : ℕ => ENNReal.ofReal
      (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular /
        (Fintype.card (D n) : ℝ))) atTop) atTop ∧
    (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ENNReal.ofReal (cL / 2) ≤
      liminf (fun n => limsup (fun j : ℕ => ENNReal.ofReal
      (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y (φ n) j).regular /
        (Fintype.card (D (φ n)) : ℝ))) atTop) atTop) ∧
    ∀ b : ENNReal, b < ENNReal.ofReal (cL / 2) → ∀ᶠ n in atTop,
      ∀ N : ℕ, ∃ j ≥ N, 0 < j ∧ b < (fun j : ℕ => ENNReal.ofReal
      (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular /
        (Fintype.card (D n) : ℝ))) j := by
  let label := fun n i c => (Fintype.equivFinOfCardEq (count n i c)).symm
  let E := fun n i => volumeDiscCenterPacking (e n i) (deg n i) (center n i)
    (label n i) (disc n i)
  have step : ∀ n i c j k, σ n i (E n i ⟨c,j,k⟩) = E n i ⟨c,j+1,k⟩ :=
    fun n i c j k => turn n i c (label n i c k) j
  refine ⟨e08_sheet_liminf ρ eps pos σ null e deg E step r intersection hm Y hc lower, ?_⟩
  obtain ⟨hp, eventual⟩ := d08_sheet_half ρ eps pos σ null e deg E step r intersection hm Y hc lower
  exact volume_frequent_section_tail (fun n : ℕ => fun j : ℕ => ENNReal.ofReal
      (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular /
        (Fintype.card (D n) : ℝ))) hp
    (le_liminf_of_le (by isBoundedDefault) eventual)
#print axioms volume_center_sheet_liminf
end Q473Plus.Cad
