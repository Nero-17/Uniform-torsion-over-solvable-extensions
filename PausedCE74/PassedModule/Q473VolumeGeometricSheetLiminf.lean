import Q473VolumeCenterSheetLiminf
import Q473VolumeGeometricFixed
import Q473VolumeDiscCenterMass
import Q473VolumeFrequentSectionTail
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad
open Fin.CommRing in
theorem volume_geometric_sheet_liminf {J P ι G : Type} [Group G] [Group P] [Fintype J]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] [∀ n, Fintype (G ⧸ N n)]
    (anti : Antitone N) (mon : G →* P)
    (kernel : ∀ g : G, (∀ n, g ∈ N n) → mon g = 1)
    (pages : ∀ n, (G ⧸ N n) ≃ D n)
    (γ : J → G) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, J → Equiv.Perm (D n))
    (equivariant : ∀ n i x, pages n (γ i • x) = σ n i (pages n x))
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
      (r + 1 : ℝ) * ∑ i, intersection i * ((∑ y ∈ discMarked (mon (γ i)) (eps i) (e n i), e n i y * deg n i y : ℕ) : ℝ) ≤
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
  exact volume_center_sheet_liminf (fun i => mon (γ i)) eps pos σ
    (fun i k => volume_normal_geometric_zero N anti mon kernel pages (γ i)
      (fun n => σ n i) (fun n => equivariant n i) k)
    e deg center disc count turn r intersection hm Y hc lower
#print axioms volume_geometric_sheet_liminf
end Q473Plus.Cad
