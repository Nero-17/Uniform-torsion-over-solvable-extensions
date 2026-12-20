import Q473VolumePushMarkedMultiple
import Q473VolumeFactorialLoss
import Q473VolumePushMultiple
import TowerAtlasUpper
import TowerAtlasSubsequence
import TowerSharedSubsequence
import Q473Plus.Volume.MarkedAtlasCost
open Filter Topology AlgebraicGeometry Module Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000

theorem volume_push_factorial_layer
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
    (n r : ℕ) (d : ℕ → ℕ) (rank : ℕ → ι → ℕ)
    (boundary : ι → Polynomial ℝ) (intersection : ι → ℝ)
    (bd : ∀ i, (boundary i).natDegree ≤ r)
    (lead : ∀ i, (r.factorial : ℝ) * (boundary i).coeff r = intersection i)
    (error : ℕ → ι → Polynomial ℝ)
    (small : ∀ j i, (error j i).degree < (r : WithBot ℕ))
    (mass : ∀ i, Tendsto (fun j => (rank j i : ℝ) / d j) atTop (𝓝 0))
    (hilbert : ∀ i, ∀ᶠ k in atTop,
      (finrank ℂ (B k i).sections : ℝ) =
        (rank n i : ℝ) * (boundary i).eval ((q * k : ℕ) : ℝ) +
          (error n i).eval ((q * k : ℕ) : ℝ))
    {v c : ℝ}
    (upper : ∀ t, v < t → ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / ((q * k : ℕ) : ℝ)^(r+1) * finrank ℂ (P k) ≤ t)
    (C : ℝ) (base : ℕ → ℕ)
    (err : ∀ᶠ k in atTop,
      |(finrank ℂ (A k) : ℝ) - (d n : ℝ) * base (q * k)| ≤
      (d n : ℝ) * (C * ((q * k : ℕ) : ℝ)^r))
    (peak : Tendsto (fun k => (base (q * φ k) : ℝ) /
      ((q * φ k : ℕ) : ℝ)^(r+1)) atTop (𝓝 c)) :
    (d n : ℝ) * (((r+1).factorial : ℝ) * c) -
      (r + 1 : ℝ) * (∑ i, intersection i * rank n i) ≤ v ∧
    Tendsto (fun j => ((r + 1 : ℝ) * (∑ i, intersection i * rank j i)) /
      d j) atTop (𝓝 0) := by
  let p := fun j i => Polynomial.C (rank j i : ℝ) * boundary i + error j i
  have deg : ∀ i, (p n i).natDegree ≤ r := by
    intro i
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans Polynomial.natDegree_mul_le ?_
      simpa only [Polynomial.natDegree_C, zero_add] using bd i
    · exact Polynomial.natDegree_le_of_degree_le (small n i).le
  have h := volume_boundary_factorial_loss r boundary intersection lead rank error small d mass
  have loss := h.1
  constructor
  · rw [← loss n, mul_left_comm (d n : ℝ)]
    refine volume_push_marked_multiple Z W hZ w x hφ q hq chart generic matching hg
      extension he hx B (p n) r deg ?_ upper (d n) C base err peak
    intro i
    filter_upwards [hilbert i] with k hk
    simpa only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using hk
  · simpa only [loss] using h.2

#print axioms volume_push_factorial_layer
end Q473Plus.Cad
