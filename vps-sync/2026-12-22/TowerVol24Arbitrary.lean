import TowerBranches
open Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

open Fin.CommRing in
theorem arbitrary_disc_mass {D : ℕ → Type} [∀ n, Fintype (D n)]
    (σ : ∀ n, Equiv.Perm (D n)) {A : Type} [Group A] (t : A)
    (null : ∀ k : ℕ, t ^ k ≠ 1 →
      Tendsto (fun n => ((fixedSheets (σ n) k).card : ℝ) / Fintype.card (D n))
        atTop (𝓝 0))
    {w : ℝ} (hw : 0 < w) {C : ℕ → Type} [∀ n, Fintype (C n)]
    (e deg : ∀ n, C n → ℕ) [∀ n c, NeZero (e n c)]
    (E : ∀ n, (Σ c, Fin (e n c) × Fin (deg n c)) ≃ D n)
    (step : ∀ n c i j, σ n (E n ⟨c,i,j⟩) = E n ⟨c,i+1,j⟩) :
    Tendsto (fun n => ((∑ c ∈ discMarked t w (e n), e n c * deg n c : ℕ) : ℝ) /
      Fintype.card (D n)) atTop (𝓝 0) := by
  refine markedSheetRatio_tendsto_zero t hw (fun n => discMarked t w (e n))
    (fun n c => cycleSheets (discEmbedding (E n) c)) e deg σ
    (fun n => Fintype.card (D n)) ?_ ?_ ?_ ?_ ?_
  · intro n
    apply cycleSheets_disjoint
    intro c _ b _ hne i j he
    exact hne (congrArg Sigma.fst ((E n).injective he))
  · intro n c _
    exact cycleSheets_card _
  · intro n c _
    exact cycleSheets_fixed _ _ (step n c)
  · intro n c h
    exact (Finset.mem_filter.mp h).2
  · intro k _ hk
    exact null k hk

#print axioms arbitrary_disc_mass
end Q473Plus.Cad
