import Q473VolumeSharpJointMarkedRetained
import Q473VolumeLocalRank
open AlgebraicGeometry Module Filter Topology Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 4800000
theorem volume_sharp_atlas_joint_retained {J : Type} [Fintype J]
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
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
    (hx : ∀ n i j, x n i j ≠ 0)
    [∀ n i j, IsNoetherianRing (Fibre (x n i) j)]
    (B : ∀ n k i, BoundaryAtlas (chart n k) (x n i) (m k))
    [∀ n k i, FiniteDimensional ℂ (B n k i).sections]
    (r : ℕ) (q : J → Polynomial ℝ) (bd : ∀ i, (q i).natDegree ≤ r)
    (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (q i).coeff r = intersection i)
    {S : ℕ → J → Type} [∀ n i, Fintype (S n i)]
    (marked : ∀ n i, S n i → Prop) [∀ n i, DecidablePred (marked n i)]
    (d φ ψ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (hψ : Tendsto ψ atTop atTop)
    (hd : ∀ n, 0 < d n)
    (mass : ∀ i, Tendsto (fun n =>
      ((Finset.univ.filter (marked n i)).card : ℝ) / d n) atTop (𝓝 0))
    (localBound : ∀ n i, ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (finrank ℂ (B n k i).sections : ℝ) ≤
        ((Finset.univ.filter (marked n i)).card : ℝ) * (q i).eval (m k : ℝ) + E.eval (m k : ℝ))
    {c : ℝ} (hc : 0 < c)
    (peak : ∀ n, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      2 * c - ε < ((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) *
        finrank ℂ (A n (ψ k)) / d n) :
    let res := fun n k => LinearMap.pi fun i : J => LinearMap.pi fun j : I n =>
      ((Ideal.span ({x n i j ^ m k} : Set Γ(Z n, U n j))).restrictScalars ℂ).mkQ.comp (chart n k j)
    ∀ᶠ n in atTop, ∀ᶠ k in atTop, c <
      ((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) *
        finrank ℂ (LinearMap.ker (res (φ n) (ψ k))) / d (φ n) := by
  intro res
  refine volume_sharp_joint_marked_retained r q intersection lead marked d φ hφ mass hd m ψ hψ
    res hm bd (fun n k i => finrank ℂ (B n k i).sections) ?_ localBound hc ?_
  · intro n k
    rw [← Finset.mul_sum]
    exact marked_local_image_cost (Z n) (U n) (hZ n) (w n k) (m k) (x n) (chart n k)
      (generic n k) (matching n k) (hx n) (B n k)
  · apply Eventually.of_forall
    intro n
    filter_upwards [peak (φ n) (c / 2) (half_pos hc)] with k hk
    linarith only [hk]

#print axioms volume_sharp_atlas_joint_retained
end Q473Plus.Cad
