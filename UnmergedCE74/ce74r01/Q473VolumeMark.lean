import TowerBranches
open Q473Plus.Volume.Cartier
open scoped Classical

open MeasureTheory Filter Set Topology Q473Plus.Volume
namespace Q473Plus.Cad

variable {U V G : Type} [Group U] [Group V] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

/- C n indexes only marked components. No chart on the complement is needed. -/
open Fin.CommRing in theorem q473_ray_partial_cycle_mass (π : U →* V) (sur : Function.Surjective π)
    (γ : U →* G) (μ : Measure G) [IsProbabilityMeasure μ]
    (hi : ∀ a : G, ∀ S : Set G, μ ((fun x => a * x) ⁻¹' S) = μ S)
    (T : ℕ → Subgroup G) [∀ j, Fintype (G ⧸ T j)]
    (hc : ∀ j, IsClosed (T j : Set G)) (hm : Antitone T)
    (σ : ∀ j, V →* Equiv.Perm (G ⧸ T j))
    (same : ∀ j a n, fixedSheets (σ j (π a)) n =
        fixedSheets (MulAction.toPermHom G (G ⧸ T j) (γ a)) n)
    {A : Type} [Group A] (ρ : V →* A) (loop : V)
    (null : ∀ a : U, ρ (π a) ≠ 1 →
      μ (conjugacyEvent (γ a) (⋂ j, (T j : Set G))) = 0)
    {ε length : ℚ} (short : ε * length < 1) (pos : 0 < ((ε * length : ℚ) : ℝ))
    {C : ℕ → Type} [∀ n, Fintype (C n)]
    (e deg : ∀ n, C n → ℕ) [∀ n c, NeZero (e n c)]
    (r : ∀ n, C n → Ray)
    (hl : ∀ n c, (r n c).length = length) (he : ∀ n c, (r n c).e = e n c)
    (hf : ∀ n c, (r n c).finiteRay ↔ orderOf (ρ loop) ≠ 0)
    (ho : ∀ n c, (r n c).finiteRay → (r n c).order = orderOf (ρ loop))
    (marked : ∀ n c, (r n c).marked ε)
    (E : ∀ n c, (Fin (e n c) × Fin (deg n c)) ↪ (G ⧸ T n))
    (sep : ∀ n c b, c ≠ b → ∀ i j, E n c i ≠ E n b j)
    (step : ∀ n c i j, σ n loop (E n c (i,j)) = E n c (i+1,j)) :
    Tendsto (fun n => ((∑ c, e n c * deg n c : ℕ) : ℝ) /
      Fintype.card (G ⧸ T n)) atTop (𝓝 0) := by
  refine descended_marked_mass π sur γ μ hi T hc hm σ same ρ loop null pos
    (fun n => (Finset.univ : Finset (C n))) (fun n c => cycleSheets (E n c))
    e deg ?_ ?_ ?_ ?_
  · intro n
    apply cycleSheets_disjoint
    intro c _ b _ hne i j h
    exact sep n c b hne i j h
  · intro n c _
    exact cycleSheets_card _
  · intro n c _
    exact cycleSheets_fixed _ _ (step n c)
  · intro n c _
    have h : c ∈ discMarked (ρ loop) ((ε * length : ℚ) : ℝ) (e n) := by
      rw [← short_branch_marking (ρ loop) ε length short (r n) (e n)
        (hl n) (he n) (hf n) (ho n)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, marked n c⟩
    exact (Finset.mem_filter.mp h).2

end Q473Plus.Cad
