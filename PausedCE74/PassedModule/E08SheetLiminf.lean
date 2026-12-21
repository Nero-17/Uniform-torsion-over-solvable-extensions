import D08SheetHalf
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad
open Fin.CommRing in
theorem e08_sheet_liminf {J P ι : Type} [Group P] [Fintype J]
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
    0 < liminf (fun n => limsup (fun j : ℕ => ENNReal.ofReal
      (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular /
        (Fintype.card (D n) : ℝ))) atTop) atTop := by
  obtain ⟨hp, eventual⟩ := d08_sheet_half ρ eps pos σ null e deg E step r intersection hm Y hc lower
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hp) (le_liminf_of_le (by isBoundedDefault) eventual)

#print axioms e08_sheet_liminf
end Q473Plus.Cad

