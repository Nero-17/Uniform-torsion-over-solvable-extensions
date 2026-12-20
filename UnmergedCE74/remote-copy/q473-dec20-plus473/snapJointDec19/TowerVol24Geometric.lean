import TowerBranches
import TowerVol24Atlas
import TowerVol24Growth
open AlgebraicGeometry
open MeasureTheory Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad
variable {U V G : Type} [Group U] [Group V] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000
open Fin.CommRing in
theorem tower_vol24_geometric_limit {ι J : Type} [Fintype J]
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
    (Z : ℕ → Scheme.{0}) [∀ n, AlgebraicGeometry.IsIntegral (Z n)]
    [∀ n, Algebra ℂ (Z n).functionField]
    {I : ℕ → Type} [∀ n, Finite (I n)]
    (opens : ∀ n, I n → (Z n).Opens) [∀ n j, Nonempty (opens n j)]
    [∀ n j, Algebra ℂ Γ(Z n, opens n j)]
    (hZ : ∀ n j (z : ℂ), (Z n).germToFunctionField (opens n j)
      (algebraMap ℂ Γ(Z n, opens n j) z) = algebraMap ℂ (Z n).functionField z)
    (triv : ∀ n, ℕ → I n → (Z n).functionFieldˣ)
    (x : ∀ n, J → ∀ j, Γ(Z n, opens n j))
    {Sec : ℕ → ℕ → Type} [∀ n k, AddCommGroup (Sec n k)] [∀ n k, Module ℂ (Sec n k)]
    [∀ n k, FiniteDimensional ℂ (Sec n k)]
    (chart : ∀ n k j, Sec n k →ₗ[ℂ] Γ(Z n, opens n j))
    (generic : ∀ n k, Sec n k →ₗ[ℂ] (Z n).functionField)
    (matching : ∀ n k t j, genericSection (Z n) (opens n) (triv n k) j (hZ n j)
      (chart n k j t) = generic n k t)
    (hg : ∀ n k, Function.Injective (generic n k))
    (extension : ∀ n k, ↥(markedCoefficientSpace (Z n) (opens n) (hZ n) (triv n k) (m k) (x n))
      →ₗ[ℂ] (X n k).regular)
    (he : ∀ n k, Function.Injective (extension n k))
    (hx : ∀ n i j, x n i j ≠ 0)
    [∀ n i j, IsNoetherianRing (Fibre (x n i) j)]
    (B : ∀ n k i, BoundaryAtlas (chart n k) (x n i) (m k))
    [∀ n k i, FiniteDimensional ℂ (B n k i).sections]
    (p : ℕ → J → Polynomial ℝ) (degree : ∀ n i, (p n i).natDegree ≤ r)
    (hilbert : ∀ n i, ∀ᶠ k in atTop, (finrank ℂ (B n k i).sections : ℝ) = (p n i).eval (m k : ℝ))
    (base : ℝ) (positive : 0 < base) (weight : J → ℝ)
    (L : ℕ → ℕ) (sub : ℕ → ℕ) (hs : StrictMono sub)
    (peak : Tendsto (fun j => ((r+1).factorial : ℝ) /
      (m (sub j) : ℝ)^(r+1) * L (sub j)) atTop (𝓝 base))
    (err : ℕ → ℕ → ℕ)
    (compare : ∀ n, ∀ᶠ k in atTop,
      Fintype.card (G ⧸ T n) * L k ≤ finrank ℂ (Sec n k) + err n k)
    (bound : ∀ n, ∃ c : ℝ, ∀ᶠ k in atTop, (err n k : ℝ) ≤ c * (m k : ℝ)^r)
    (coefficient : ∀ n i, ((r+1).factorial : ℝ) * (p n i).coeff r = weight i *
      ((∑ x ∈ discMarked (ρ (loop i)) (w i) (e n i), e n i x * deg n i x : ℕ) : ℝ)) :
    0 < liminf (fun n => ENNReal.ofReal
      (sInf {t : ℝ | ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t} /
        (Fintype.card (G ⧸ T n) : ℝ))) atTop := by
  refine tower_vol24_atlas_limit (C := C)
    (fun n i => discMarked (ρ (loop i)) (w i) (e n i)) e deg
    (fun n => Fintype.card (G ⧸ T n)) (fun n => Fintype.card_pos)
    ?_ hm charts upper Z opens hZ triv x chart generic matching hg extension he hx B
    p degree hilbert base positive weight ?_ coefficient
  · intro i
    exact descended_disc_mass (C := fun n => C n i) π sur γ μ hi T hc ht σ same
      ρ (loop i) null (hw i) (fun n => e n i) (fun n => deg n i)
      (fun n => E n i) (fun n => step n i)
  · exact tower_vol24_growth hm r (fun n => Fintype.card (G ⧸ T n))
      (fun n => Fintype.card_pos) L (fun n k => finrank ℂ (Sec n k)) base sub hs peak err compare bound

#print axioms tower_vol24_geometric_limit
end Q473Plus.Cad

