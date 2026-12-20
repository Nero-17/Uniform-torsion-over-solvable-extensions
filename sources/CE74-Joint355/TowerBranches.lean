import TowerMass
import Q473Plus.Volume.DiscTower
import Q473Plus.Volume.MarkedSheets
open Q473Plus.Volume.Cartier
open scoped Classical

open MeasureTheory Filter Set Topology Q473Plus.Volume
namespace Q473Plus.Cad

variable {U V G : Type} [Group U] [Group V] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

/- The same descended permutation action controls all marked rays.
The mass counts residue sheets with ramification multiplicities. -/
open Fin.CommRing in theorem descended_disc_mass (π : U →* V) (sur : Function.Surjective π)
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
    [∀ n, Fintype (C n)]
    (e deg : ∀ n, C n → ℕ) [∀ n c, NeZero (e n c)]
    (E : ∀ n, (Σ c, Fin (e n c) × Fin (deg n c)) ≃ (G ⧸ T n))
    (step : ∀ n c i j, σ n loop (E n ⟨c, i, j⟩) = E n ⟨c, i+1, j⟩) :
    Tendsto (fun n => ((∑ c ∈ discMarked (ρ loop) w (e n), e n c * deg n c : ℕ) : ℝ) /
      Fintype.card (G ⧸ T n)) atTop (𝓝 0) := by
  refine descended_marked_mass π sur γ μ hi T hc hm σ same ρ loop null hw
    (fun n => discMarked (ρ loop) w (e n))
    (fun n c => cycleSheets (discEmbedding (E n) c)) e deg ?_ ?_ ?_ ?_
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

theorem short_branch_marking {A C : Type} [Group A] [Fintype C]
    (t : A) (ε length : ℚ) (short : ε * length < 1)
    (r : C → Ray) (e : C → ℕ)
    (hl : ∀ c, (r c).length = length) (he : ∀ c, (r c).e = e c)
    (hf : ∀ c, (r c).finiteRay ↔ orderOf t ≠ 0)
    (ho : ∀ c, (r c).finiteRay → (r c).order = orderOf t) :
    (Finset.univ.filter fun c => (r c).marked ε) =
      discMarked t ((ε * length : ℚ) : ℝ) e := by
  ext c
  simp only [discMarked, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [(r c).marked_iff_index ε (e c) (orderOf t) (he c) (hf c) (ho c), hl c,
    and_iff_right short]

end Q473Plus.Cad
