import TowerVol24Join
import TowerVol24Limit
import TowerAtlasSubsequence
open AlgebraicGeometry Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000

theorem tower_vol24_atlas_limit {ι J : Type} [Fintype J]
    {C : ℕ → J → Type} (marked : ∀ n i, Finset (C n i))
    (e deg : ∀ n i, C n i → ℕ)
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (small : ∀ i, Tendsto (fun n =>
      ((∑ x ∈ marked n i, e n i x * deg n i x : ℕ) : ℝ) / (d n : ℝ)) atTop (𝓝 0))
    {r : ℕ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {X : ℕ → ∀ k, Resolution ι (m k)}
    {W : ℕ → Type} [∀ n, Field (W n)] [∀ n, Algebra ℂ (W n)]
    {v : ℕ → ℝ} (charts : ∀ n, RegularSectionCharts r m (X n) (W n) (v n))
    (upper : ∀ n, ∀ t : ℝ, v n < t → ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t)
    (Z : ℕ → Scheme.{0}) [∀ n, AlgebraicGeometry.IsIntegral (Z n)]
    [∀ n, Algebra ℂ (Z n).functionField]
    {I : ℕ → Type} [∀ n, Finite (I n)]
    (U : ∀ n, I n → (Z n).Opens) [∀ n j, Nonempty (U n j)]
    [∀ n j, Algebra ℂ Γ(Z n, U n j)]
    (hZ : ∀ n j (z : ℂ), (Z n).germToFunctionField (U n j)
      (algebraMap ℂ Γ(Z n, U n j) z) = algebraMap ℂ (Z n).functionField z)
    (w : ∀ n, ℕ → I n → (Z n).functionFieldˣ)
    (x : ∀ n, J → ∀ j, Γ(Z n, U n j))
    {A : ℕ → ℕ → Type} [∀ n k, AddCommGroup (A n k)] [∀ n k, Module ℂ (A n k)]
    [∀ n k, FiniteDimensional ℂ (A n k)]
    (chart : ∀ n k j, A n k →ₗ[ℂ] Γ(Z n, U n j))
    (generic : ∀ n k, A n k →ₗ[ℂ] (Z n).functionField)
    (matching : ∀ n k t j, genericSection (Z n) (U n) (w n k) j (hZ n j)
      (chart n k j t) = generic n k t)
    (hg : ∀ n k, Function.Injective (generic n k))
    (extension : ∀ n k, ↥(markedCoefficientSpace (Z n) (U n) (hZ n) (w n k) (m k) (x n))
      →ₗ[ℂ] (X n k).regular)
    (he : ∀ n k, Function.Injective (extension n k))
    (hx : ∀ n i j, x n i j ≠ 0)
    [∀ n i j, IsNoetherianRing (Fibre (x n i) j)]
    (B : ∀ n k i, BoundaryAtlas (chart n k) (x n i) (m k))
    [∀ n k i, FiniteDimensional ℂ (B n k i).sections]
    (p : ℕ → J → Polynomial ℝ) (degree : ∀ n i, (p n i).natDegree ≤ r)
    (hilbert : ∀ n i, ∀ᶠ k in atTop, (finrank ℂ (B n k i).sections : ℝ) = (p n i).eval (m k : ℝ))
    (base : ℝ) (positive : 0 < base) (weight : J → ℝ)
    (growth : ∀ n t, t < (d n : ℝ) * base → ∀ N : ℕ, ∃ k ≥ N,
      t < ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (A n k))
    (coefficient : ∀ n i, ((r+1).factorial : ℝ) * (p n i).coeff r = weight i *
      ((∑ x ∈ marked n i, e n i x * deg n i x : ℕ) : ℝ)) :
    0 < liminf (fun n => ENNReal.ofReal
      (sInf {t : ℝ | ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t} /
        (d n : ℝ))) atTop := by
  refine tower_vol24_dvr_limit marked e deg d hd small hm charts upper
    (fun n k => finrank ℂ (A n k)) (fun n k i => finrank ℂ (B n k i).sections)
    ?_ p degree hilbert base positive weight growth coefficient
  intro n
  exact Eventually.of_forall fun k => marked_atlas_cost (Z n) (U n) (hZ n)
    (w n k) (m k) (x n) (chart n k) (generic n k) (matching n k) (hg n k)
    (extension n k) (he n k) (hx n) (B n k)

#print axioms tower_vol24_atlas_limit
end Q473Plus.Cad
