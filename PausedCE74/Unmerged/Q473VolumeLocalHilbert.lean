import Q473VolumeLocalRank
import TowerAtlasSubsequence
import TowerPolyNormalized
open AlgebraicGeometry Module Filter Topology Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
theorem marked_local_rank_hilbert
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
    (p : ι → Polynomial ℝ) (r : ℕ) (deg : ∀ i, (p i).natDegree ≤ r)
    (hilb : ∀ i, ∀ᶠ k in atTop, (finrank ℂ (B k i).sections : ℝ) = (p i).eval (m k : ℝ))
    (t : ℝ) (ht : (∑ i, ((r+1).factorial : ℝ) * (p i).coeff r) < t) :
    ∀ᶠ k in atTop,
      let f := LinearMap.pi fun v : ι => LinearMap.pi fun j : J =>
        ((Ideal.span ({x v j ^ m k} : Set Γ(Z, W j))).restrictScalars ℂ).mkQ.comp (chart k j)
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (LinearMap.range f) < t := by
  classical
  have lim : Tendsto (fun k => ∑ i, ((r+1).factorial : ℝ) *
      ((p i).eval (m k : ℝ) / (m k : ℝ)^r)) atTop
      (𝓝 (∑ i, ((r+1).factorial : ℝ) * (p i).coeff r)) := by
    apply tendsto_finsetSum
    intro i _
    exact (tower_poly_normalized hm (p i) r (deg i)).const_mul _
  filter_upwards [hm.eventually (eventually_gt_atTop 0), Filter.eventually_all.mpr hilb,
    lim.eventually (gt_mem_nhds ht)] with k hk he hl
  have h := marked_local_image_cost Z W hZ (w k) (m k) x (chart k) (generic k)
    (matching k) hx (B k)
  have h' := tower_normalized_cost r (m k) _ 0
    (fun i => finrank ℂ (B k i).sections) hk (h.trans (Nat.le_add_left _ 0))
  simp only [Nat.cast_zero, mul_zero, zero_add, he] at h'
  exact lt_of_le_of_lt h' hl
end Q473Plus.Cad

