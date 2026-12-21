import Q473VolumePushMultiple
import TowerAtlasUpper
import TowerAtlasSubsequence
import TowerSharedSubsequence
import Q473Plus.Volume.MarkedAtlasCost
open Filter Topology AlgebraicGeometry Module Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000

theorem volume_push_marked_multiple
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    {J ι : Type} [Finite J] [Fintype ι]
    (W : J → Z.Opens) [∀ j, Nonempty (W j)] [∀ j, Algebra ℂ Γ(Z, W j)]
    (hZ : ∀ j (z : ℂ), Z.germToFunctionField (W j) (algebraMap ℂ Γ(Z, W j) z) =
      algebraMap ℂ Z.functionField z)
    (w : ℕ → J → Z.functionFieldˣ) (x : ι → ∀ j, Γ(Z, W j))
    {A P : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    [∀ k, FiniteDimensional ℂ (A k)]
    [∀ k, AddCommGroup (P k)] [∀ k, Module ℂ (P k)] [∀ k, FiniteDimensional ℂ (P k)]
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (q : ℕ) (hq : 0 < q)
    (chart : ∀ k j, A k →ₗ[ℂ] Γ(Z, W j)) (generic : ∀ k, A k →ₗ[ℂ] Z.functionField)
    (matching : ∀ k t j, genericSection Z W (w k) j (hZ j) (chart k j t) = generic k t)
    (hg : ∀ k, Function.Injective (generic k))
    (extension : ∀ k, ↥(markedCoefficientSpace Z W hZ (w k) (q * k) x) →ₗ[ℂ] P k)
    (he : ∀ k, Function.Injective (extension k))
    (hx : ∀ v i, x v i ≠ 0)
    [∀ v i, IsNoetherianRing (Fibre (x v) i)]
    (B : ∀ k v, BoundaryAtlas (chart k) (x v) (q * k))
    [∀ k v, FiniteDimensional ℂ (B k v).sections]
    (p : ι → Polynomial ℝ) (r : ℕ) (deg : ∀ i, (p i).natDegree ≤ r)
    (hilbert : ∀ i, ∀ᶠ k in atTop,
      (finrank ℂ (B k i).sections : ℝ) = (p i).eval ((q * k : ℕ) : ℝ))
    {v c : ℝ}
    (upper : ∀ t, v < t → ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / ((q * k : ℕ) : ℝ)^(r+1) * finrank ℂ (P k) ≤ t)
    (d : ℕ) (C : ℝ) (base : ℕ → ℕ)
    (err : ∀ᶠ k in atTop,
      |(finrank ℂ (A k) : ℝ) - (d : ℝ) * base (q * k)| ≤
      (d : ℝ) * (C * ((q * k : ℕ) : ℝ)^r))
    (peak : Tendsto (fun k => (base (q * φ k) : ℝ) /
      ((q * φ k : ℕ) : ℝ)^(r+1)) atTop (𝓝 c)) :
    ((r+1).factorial : ℝ) * ((d : ℝ) * c) -
      (∑ i, ((r+1).factorial : ℝ) * (p i).coeff r) ≤ v := by
  have hm : Tendsto (fun k : ℕ => q * k) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with k hk
    exact hk.trans (Nat.le_mul_of_pos_left _ hq)
  have div : Tendsto (fun m : ℕ => m / q) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b * q)] with m h
    exact (Nat.le_div_iff_mul_le hq).mpr h
  have bound : ∀ᶠ m : ℕ in atTop, q ∣ m →
      |(finrank ℂ (A (m / q)) : ℝ) - (d : ℝ) * base m| ≤
        (d : ℝ) * (C * (m : ℝ)^r) := by
    filter_upwards [div.eventually err] with m h hd
    change |(finrank ℂ (A (m / q)) : ℝ) - (d : ℝ) * base (q * (m / q))| ≤
      (d : ℝ) * (C * ((q * (m / q) : ℕ) : ℝ)^r) at h
    rwa [Nat.mul_div_cancel' hd] at h
  have pull := (volume_push_multiple_peak q hq φ hφ r d C
    (fun m => finrank ℂ (A (m / q))) base c bound peak).2
  refine tower_atlas_upper Z W hZ w x hφ hm chart generic matching hg extension he hx
    B p r deg hilbert upper ?_
  apply (pull.const_mul ((r+1).factorial : ℝ)).congr'
  filter_upwards with k
  try dsimp only
  rw [Nat.mul_div_cancel_left _ hq]
  ring

#print axioms volume_push_marked_multiple
end Q473Plus.Cad
