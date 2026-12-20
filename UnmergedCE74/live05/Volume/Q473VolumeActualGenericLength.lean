import Q473VolumeBranchSheetLimit

open Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

open Fin.CommRing in
theorem volume_actual_generic_length {J P : Type} [Group P]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (ρ : J → P) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, J → Equiv.Perm (D n))
    (null : ∀ i k, ρ i ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i x, NeZero (e n i x)]
    (E : ∀ n i, (Σ x, Fin (e n i x) × Fin (deg n i x)) ≃ D n)
    (step : ∀ n i x j k, σ n i (E n i ⟨x,j,k⟩) = E n i ⟨x,j+1,k⟩) :
    let rank := fun n i => (Finset.univ.filter (fun d : D n =>
      ((E n i).symm d).1 ∈ discMarked (ρ i) (eps i) (e n i))).card
    (∀ n i, rank n i =
      ∑ y ∈ discMarked (ρ i) (eps i) (e n i), e n i y * deg n i y) ∧
    (∀ i, Tendsto (fun n => (rank n i : ℝ) / Fintype.card (D n)) atTop (𝓝 0)) ∧
    (∀ n i, Fintype.card (D n) = ∑ y, e n i y * deg n i y) := by
  let label := fun n i (d : D n) => ((E n i).symm d).1
  have tag : ∀ n i x j k, label n i (E n i ⟨x,j,k⟩) = x := by
    intro n i x j k
    simp [label]
  have h := fun i => branch_sheet_limit (C := fun n => C n i) (ρ i) (pos i)
    (fun n => σ n i) (null i) (fun n => e n i) (fun n => deg n i)
    (fun n => E n i) (fun n => step n i) (fun n => label n i) (fun n => tag n i)
  exact ⟨fun n i => branch_sheet_mass (e n i) (deg n i) (E n i) (label n i)
    (tag n i) (discMarked (ρ i) (eps i) (e n i)), fun i => (h i).2,
    fun n i => (h i).1 n⟩

end Q473Plus.Cad
