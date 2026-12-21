import TowerBranches
import TowerVol24Lead
import Q473VolumeBranchOrbit

open Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

theorem branch_sheet_mass {C D : Type} [Fintype C] [Fintype D]
    (e deg : C → ℕ) (E : (Σ c, Fin (e c) × Fin (deg c)) ≃ D)
    (label : D → C) (tag : ∀ c j k, label (E ⟨c,j,k⟩) = c)
    (s : Finset C) :
    (Finset.univ.filter (fun d => label d ∈ s)).card =
      ∑ c ∈ s, e c * deg c := by
  let u := s.sigma (fun c => (Finset.univ : Finset (Fin (e c) × Fin (deg c))))
  have hu : u.card = ∑ c ∈ s, e c * deg c := by
    simp [u, Finset.card_sigma]
  rw [← hu]
  symm
  apply Finset.card_bij (fun z _ => E z)
  · rintro ⟨c,j,k⟩ hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [tag]
      exact (Finset.mem_sigma.mp hz).1⟩
  · intro a _ b _ h
    exact E.injective h
  · intro d hd
    obtain ⟨⟨c,j,k⟩, rfl⟩ := E.surjective d
    have hc := (Finset.mem_filter.mp hd).2
    rw [tag] at hc
    exact ⟨⟨c,j,k⟩, Finset.mem_sigma.mpr ⟨hc, Finset.mem_univ _⟩, rfl⟩

open Fin.CommRing in
theorem branch_disc_mass {I C D P : Type} [Fintype I] [Fintype C] [Fintype D]
    [Group P] (t : P) (ε : ℝ) (branch : I → C) (deg : C → ℕ)
    (count : ∀ c, Fintype.card {i // branch i = c} = deg c)
    {e : ℕ} [NeZero e] (b : I × Fin e ≃ D) (σ : Equiv.Perm D)
    (step : ∀ i (j : Fin e), σ (b (i,j)) = b (i,j+1)) :
    (Finset.univ.filter (fun d =>
      branch (b.symm d).1 ∈ discMarked t ε (fun _ : C => e))).card =
        ∑ c ∈ discMarked t ε (fun _ : C => e), e * deg c := by
  obtain ⟨E, _, tag⟩ := Q473.Volume.branch_orbit_sheets branch deg count b σ step
  exact branch_sheet_mass (fun _ => e) deg E (fun d => branch (b.symm d).1) tag
    (discMarked t ε (fun _ : C => e))

end Q473Plus.Cad
