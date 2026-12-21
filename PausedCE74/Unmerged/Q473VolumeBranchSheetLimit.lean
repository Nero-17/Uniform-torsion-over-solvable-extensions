import Q473VolumeBranchMass
import TowerVol24Full

open Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

open Fin.CommRing in
theorem branch_sheet_limit {P : Type} [Group P] (t : P) {w : ℝ} (hw : 0 < w)
    {D C : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    [∀ n, Fintype (C n)] (σ : ∀ n, Equiv.Perm (D n))
    (null : ∀ k : ℕ, t ^ k ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    (e deg : ∀ n, C n → ℕ) [∀ n c, NeZero (e n c)]
    (E : ∀ n, (Σ c, Fin (e n c) × Fin (deg n c)) ≃ D n)
    (step : ∀ n c i j, σ n (E n ⟨c,i,j⟩) = E n ⟨c,i+1,j⟩)
    (label : ∀ n, D n → C n)
    (tag : ∀ n c i j, label n (E n ⟨c,i,j⟩) = c) :
    (∀ n, Fintype.card (D n) = ∑ c, e n c * deg n c) ∧
    Tendsto (fun n => ((Finset.univ.filter (fun d : D n =>
      label n d ∈ discMarked t w (e n))).card : ℝ) / Fintype.card (D n))
      atTop (𝓝 0) := by
  constructor
  · intro n
    simpa using branch_sheet_mass (e n) (deg n) (E n) (label n) (tag n) Finset.univ
  · have h := arbitrary_disc_mass (C := C) σ t null hw e deg E step
    refine h.congr' (Eventually.of_forall fun n => ?_)
    exact congrArg (fun a : ℕ => (a : ℝ) / Fintype.card (D n))
      (branch_sheet_mass (e n) (deg n) (E n) (label n) (tag n) (discMarked t w (e n))).symm

end Q473Plus.Cad
