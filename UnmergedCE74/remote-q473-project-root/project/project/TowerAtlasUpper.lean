import TowerAtlasSubsequence
import TowerSharedSubsequence
import Q473Plus.Volume.MarkedAtlasCost
open Filter Topology AlgebraicGeometry Module Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000

theorem tower_atlas_upper
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    {J ι : Type} [Finite J] [Fintype ι]
    (W : J → Z.Opens) [∀ j, Nonempty (W j)] [∀ j, Algebra ℂ Γ(Z, W j)]
    (hZ : ∀ j (z : ℂ), Z.germToFunctionField (W j) (algebraMap ℂ Γ(Z, W j) z) =
      algebraMap ℂ Z.functionField z)
    (w : ℕ → J → Z.functionFieldˣ) (x : ι → ∀ j, Γ(Z, W j))
    {A P : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    [∀ k, FiniteDimensional ℂ (A k)]
    [∀ k, AddCommGroup (P k)] [∀ k, Module ℂ (P k)] [∀ k, FiniteDimensional ℂ (P k)]
    {φ m : ℕ → ℕ} (hφ : StrictMono φ) (hm : Tendsto m atTop atTop)
    (chart : ∀ k j, A k →ₗ[ℂ] Γ(Z, W j)) (generic : ∀ k, A k →ₗ[ℂ] Z.functionField)
    (matching : ∀ k t j, genericSection Z W (w k) j (hZ j) (chart k j t) = generic k t)
    (hg : ∀ k, Function.Injective (generic k))
    (extension : ∀ k, ↥(markedCoefficientSpace Z W hZ (w k) (m k) x) →ₗ[ℂ] P k)
    (he : ∀ k, Function.Injective (extension k))
    (hx : ∀ v i, x v i ≠ 0)
    [∀ v i, IsNoetherianRing (Fibre (x v) i)]
    (B : ∀ k v, BoundaryAtlas (chart k) (x v) (m k))
    [∀ k v, FiniteDimensional ℂ (B k v).sections]
    (p : ι → Polynomial ℝ) (r : ℕ) (deg : ∀ i, (p i).natDegree ≤ r)
    (hilbert : ∀ i, ∀ᶠ k in atTop,
      (finrank ℂ (B k i).sections : ℝ) = (p i).eval (m k : ℝ))
    {v d : ℝ}
    (upper : ∀ t, v < t → ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (P k) ≤ t)
    (hu : Tendsto (fun k => ((r+1).factorial : ℝ) / (m (φ k) : ℝ)^(r+1) *
      finrank ℂ (A (φ k))) atTop (𝓝 d)) :
    d - (∑ i, ((r+1).factorial : ℝ) * (p i).coeff r) ≤ v := by
  have lim : Tendsto (fun k => ∑ i, ((r+1).factorial : ℝ) * ((p i).eval (m k : ℝ) / (m k : ℝ)^r))
      atTop (𝓝 (∑ i, ((r+1).factorial : ℝ) * (p i).coeff r)) := by
    apply tendsto_finsetSum
    intro i _
    exact (tower_poly_normalized hm (p i) r (deg i)).const_mul _
  by_contra! bad
  obtain ⟨t, ht, ht'⟩ := exists_between bad
  have hh : d ≤ t + ∑ i, ((r+1).factorial : ℝ) * (p i).coeff r := by
    apply le_of_tendsto_of_tendsto hu ((lim.comp hφ.tendsto_atTop).const_add t)
    suffices hcomp : ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (A k) ≤
          t + ∑ i, ((r+1).factorial : ℝ) * ((p i).eval (m k : ℝ) / (m k : ℝ)^r) from
      hφ.tendsto_atTop.eventually hcomp
    filter_upwards [hm.eventually (eventually_gt_atTop 0), Filter.eventually_all.mpr hilbert,
      upper t ht] with k hk hpk hupp
    have cost := marked_atlas_cost Z W hZ (w k) (m k) x (chart k) (generic k) (matching k)
      (hg k) (extension k) (he k) hx (B k)
    have bound := tower_normalized_cost r (m k) (finrank ℂ (A k)) (finrank ℂ (P k))
      (fun i => finrank ℂ (B k i).sections) hk cost
    simp only [hpk] at bound
    exact bound.trans (add_le_add hupp le_rfl)
  exact ht'.not_ge (sub_le_iff_le_add.mpr hh)
#print axioms tower_atlas_upper
end Q473Plus.Cad

