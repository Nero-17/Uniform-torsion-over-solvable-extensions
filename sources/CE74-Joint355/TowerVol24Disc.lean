import TowerBranches
import TowerVol24Join
open MeasureTheory Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad
variable {U V G : Type} [Group U] [Group V] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

open Fin.CommRing in
theorem tower_vol24_disc_limit {ι J : Type} [Fintype J]
    (π : U →* V) (sur : Function.Surjective π)
    (γ : U →* G) (μ : Measure G) [IsProbabilityMeasure μ]
    (hi : ∀ a : G, ∀ S : Set G, μ ((fun x => a * x) ⁻¹' S) = μ S)
    (T : ℕ → Subgroup G) [∀ n, Fintype (G ⧸ T n)]
    (hc : ∀ n, IsClosed (T n : Set G)) (ht : Antitone T)
    (σ : ∀ n, V →* Equiv.Perm (G ⧸ T n))
    (same : ∀ n a k, fixedSheets (σ n (π a)) k =
        fixedSheets (MulAction.toPermHom G (G ⧸ T n) (γ a)) k)
    {A : Type} [Group A] (ρ : V →* A) (loop : J → V)
    (null : ∀ a : U, ρ (π a) ≠ 1 →
      μ (conjugacyEvent (γ a) (⋂ n, (T n : Set G))) = 0)
    (w : J → ℝ) (hw : ∀ i, 0 < w i)
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i x, NeZero (e n i x)]
    (E : ∀ n i, (Σ x, Fin (e n i x) × Fin (deg n i x)) ≃ (G ⧸ T n))
    (step : ∀ n i x j k, σ n (loop i) (E n i ⟨x, j, k⟩) = E n i ⟨x, j+1, k⟩)
    {r : ℕ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {X : ℕ → ∀ k, Resolution ι (m k)}
    {W : ℕ → Type} [∀ n, Field (W n)] [∀ n, Algebra ℂ (W n)]
    {v : ℕ → ℝ} (charts : ∀ n, RegularSectionCharts r m (X n) (W n) (v n))
    (upper : ∀ n, ∀ t : ℝ, v n < t → ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t)
    (H : ℕ → ℕ → ℕ) (B : ℕ → ℕ → J → ℕ)
    (cost : ∀ n, ∀ᶠ k in atTop,
      H n k ≤ finrank ℂ (X n k).regular + m k * ∑ i, B n k i)
    (p : ℕ → J → Polynomial ℝ) (degree : ∀ n i, (p n i).natDegree ≤ r)
    (hilbert : ∀ n i, ∀ᶠ k in atTop, (B n k i : ℝ) = (p n i).eval (m k : ℝ))
    (base : ℝ) (positive : 0 < base) (weight : J → ℝ)
    (growth : ∀ n t, t < (Fintype.card (G ⧸ T n) : ℝ) * base → ∀ N : ℕ, ∃ k ≥ N,
      t < ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * H n k)
    (coefficient : ∀ n i, ((r+1).factorial : ℝ) * (p n i).coeff r = weight i *
      ((∑ x ∈ discMarked (ρ (loop i)) (w i) (e n i), e n i x * deg n i x : ℕ) : ℝ)) :
    0 < liminf (fun n => ENNReal.ofReal
      (sInf {t : ℝ | ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t} /
        (Fintype.card (G ⧸ T n) : ℝ))) atTop := by
  refine tower_vol24_dvr_limit (C := C)
    (fun n i => discMarked (ρ (loop i)) (w i) (e n i)) e deg
    (fun n => Fintype.card (G ⧸ T n)) (fun n => Fintype.card_pos)
    ?_ hm charts upper H B cost p degree hilbert base positive weight growth coefficient
  intro i
  exact descended_disc_mass (C := fun n => C n i) π sur γ μ hi T hc ht σ same
    ρ (loop i) null (hw i) (fun n => e n i) (fun n => deg n i)
    (fun n => E n i) (fun n => step n i)

#print axioms tower_vol24_disc_limit
end Q473Plus.Cad
