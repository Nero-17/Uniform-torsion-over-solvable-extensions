import Q473VolumeAtlasChartRank
import Q473VolumeAtlasMask
import Q473VolumeAtlasGerm
import Q473VolumeProjectorRank
import Q473VolumeChartProjection
open scoped Classical
open AlgebraicGeometry Module Filter Topology Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
theorem marked_atlas_restriction_rank
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    {J ι : Type} [Finite J] [Fintype ι]
    (W : J → Z.Opens) [∀ j, Nonempty (W j)] [∀ j, Algebra ℂ Γ(Z, W j)]
    (hZ : ∀ j (z : ℂ), Z.germToFunctionField (W j) (algebraMap ℂ Γ(Z, W j) z) =
      algebraMap ℂ Z.functionField z)
    (w : ℕ → J → Z.functionFieldˣ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (x : ι → ∀ j, Γ(Z, W j))
    {A : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    [∀ k, FiniteDimensional ℂ (A k)]
    (chart : ∀ k j, A k →ₗ[ℂ] Γ(Z, W j)) (generic : ∀ k, A k →ₗ[ℂ] Z.functionField)
    (matching : ∀ k t j, genericSection Z W (w k) j (hZ j) (chart k j t) = generic k t)
    (hx : ∀ v i, x v i ≠ 0) [∀ v i, IsNoetherianRing (Fibre (x v) i)]
    (B : ∀ k v, BoundaryAtlas (chart k) (x v) (m k))
    [∀ k v, FiniteDimensional ℂ (B k v).sections]
    {C : ι → Type} [∀ i, Fintype (C i)] (marked : ∀ i, Finset (C i))
    (e d : ∀ i, C i → ℕ)
    (tag : ∀ i, J → Option (C i))
    (apart : ∀ i k (o : (B k i).O), tag i ((B k i).left o) ≠ tag i ((B k i).right o) →
      IsUnit ((B k i).F o (x i ((B k i).left o))))
    (outside : ∀ i k (a : (B k i).sections) j, (¬ ∃ y : ↥(marked i), tag i j = some y.val) →
      ∀ p : PrimeSpectrum (Fibre (x i) j),
        algebraMap (Fibre (x i) j) (Localization.AtPrime p.asIdeal) (a.val j) = 0)
    (r : ℕ) (boundary : ι → Polynomial ℝ) (bd : ∀ i, (boundary i).natDegree ≤ r)
    (error : ∀ i, C i → Polynomial ℝ)
    (small : ∀ i y, y ∈ marked i → (error i y).degree < (r : WithBot ℕ))
    (branch : ∀ i y, y ∈ marked i → ∀ᶠ k in atTop,
      (finrank ℂ (LinearMap.range (volumeBranchRestriction (B k i).sections (tag i) y)) : ℝ) = ((e i y * d i y : ℕ) : ℝ) *
      (boundary i).eval (m k : ℝ) + (error i y).eval (m k : ℝ))
    (t : ℝ) (ht : (∑ i, ((r+1).factorial : ℝ) *
      (((∑ y ∈ marked i, e i y * d i y : ℕ) : ℝ) * (boundary i).coeff r)) < t) :
    ∀ᶠ k in atTop,
      let f := LinearMap.pi fun v : ι => LinearMap.pi fun j : J =>
        ((Ideal.span ({x v j ^ m k} : Set Γ(Z, W j))).restrictScalars ℂ).mkQ.comp (chart k j)
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (LinearMap.range f) < t := by
  refine marked_atlas_chart_rank Z W hZ w hm x chart generic matching hx B marked e d tag
    (fun i k => volumeAtlasMaskStable (B k i) (tag i) (apart i k))
    (fun i k => volumeChartGerm_support (F := Fibre (x i)) (B k i).sections
      (tag i) (marked i) (outside i k)) r boundary bd error small ?_ t ht
  intro i y hy
  filter_upwards [branch i y hy] with k hk
  rw [volumeChartRange_finrank]
  exact hk

end Q473Plus.Cad
