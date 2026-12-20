import TowerPeriod

open MeasureTheory Filter Set Topology Q473Plus.Volume
namespace Q473Plus.Cad

variable {U V G : Type} [Group U] [Group V] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

/-- The same descended permutation action controls all marked rays.
The mass counts residue sheets with ramification multiplicities. -/
theorem descended_marked_mass (π : U →* V) (sur : Function.Surjective π)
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
    {w : ℝ} (hw : 0 < w) {C : ℕ → Type}
    (marked : ∀ n, Finset (C n)) (sheets : ∀ n, C n → Finset (G ⧸ T n))
    (e deg : ∀ n, C n → ℕ)
    (dis : ∀ n, (marked n : Set (C n)).PairwiseDisjoint (sheets n))
    (card : ∀ n c, c ∈ marked n → (sheets n c).card = e n c * deg n c)
    (cycle : ∀ n c, c ∈ marked n → ∀ x ∈ sheets n c, (σ n loop ^ e n c) x = x)
    (mark : ∀ n c, c ∈ marked n → MarkedIndex (orderOf (ρ loop)) w (e n c)) :
    Tendsto (fun n => ((∑ c ∈ marked n, e n c * deg n c : ℕ) : ℝ) /
      Fintype.card (G ⧸ T n)) atTop (𝓝 0) := by
  obtain ⟨a, ha, limit⟩ := period_sheet_limit π sur γ μ hi T hc hm σ same loop
  refine markedSheetRatio_tendsto_zero (ρ loop) hw marked sheets e deg
    (fun n => σ n loop) (fun n => Fintype.card (G ⧸ T n)) dis card cycle mark ?_
  intro k _ hk
  have vanish := null (a ^ k) (by rw [map_pow, ha, map_pow]; exact hk)
  rw [map_pow] at vanish
  simpa only [vanish, ENNReal.toReal_zero] using limit k

end Q473Plus.Cad
