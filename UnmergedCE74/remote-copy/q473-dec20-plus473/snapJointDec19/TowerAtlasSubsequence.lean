import TowerSharedSubsequence
import Q473Plus.Volume.MarkedAtlasCost
open Filter Topology AlgebraicGeometry Module Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000

theorem tower_normalized_cost (r m H K : ℕ) {ι : Type} [Fintype ι] (B : ι → ℕ)
    (hm : 0 < m) (h : H ≤ K + m * ∑ i, B i) :
    ((r + 1).factorial : ℝ) / (m : ℝ) ^ (r + 1) * H ≤
      ((r + 1).factorial : ℝ) / (m : ℝ) ^ (r + 1) * K +
      ∑ i, ((r + 1).factorial : ℝ) * ((B i : ℝ) / (m : ℝ) ^ r) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h' : (H : ℝ) ≤ (K : ℝ) + (m : ℝ) * ∑ i, (B i : ℝ) := by exact_mod_cast h
  refine (mul_le_mul_of_nonneg_left h'
    (show 0 ≤ ((r + 1).factorial : ℝ) / (m : ℝ) ^ (r + 1) by positivity)).trans ?_
  apply le_of_eq
  rw [← Finset.mul_sum, ← Finset.sum_div, mul_add, pow_succ]
  field_simp

theorem tower_atlas_subsequence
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
    (ha : Tendsto (fun k => ((r+1).factorial : ℝ) / (m (φ k) : ℝ)^(r+1) *
      finrank ℂ (P (φ k))) atTop (𝓝 v))
    (hu : Tendsto (fun k => ((r+1).factorial : ℝ) / (m (φ k) : ℝ)^(r+1) *
      finrank ℂ (A (φ k))) atTop (𝓝 d)) :
    d - (∑ i, ((r+1).factorial : ℝ) * (p i).coeff r) ≤ v := by
  refine tower_shared_subsequence
    (a := fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (P k))
    (u := fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (A k))
    hφ hm ha hu p r ((r+1).factorial : ℝ) deg ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0), Filter.eventually_all.mpr hilbert] with k hk hpk
  have cost := marked_atlas_cost Z W hZ (w k) (m k) x (chart k) (generic k) (matching k)
    (hg k) (extension k) (he k) hx (B k)
  have bound := tower_normalized_cost r (m k) (finrank ℂ (A k)) (finrank ℂ (P k))
    (fun i => finrank ℂ (B k i).sections) hk cost
  simpa only [hpk] using bound
#print axioms tower_atlas_subsequence
end Q473Plus.Cad
