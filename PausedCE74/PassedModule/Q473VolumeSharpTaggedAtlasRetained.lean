import Q473VolumeSharpAtlasJointRetained
import Q473VolumeTaggedRayUpper
import Q473VolumeLocalRank
open AlgebraicGeometry Module Filter Topology Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 4800000
theorem volume_sharp_tagged_atlas_retained {J : Type} [Fintype J]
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
    {C : ℕ → J → Type} (labels : ∀ n i, Finset (C n i))
    (tag : ∀ n i, I n → Option (C n i))
    (e deg : ∀ n i, C n i → ℕ)
    (centers : ∀ n i, ↥(Finset.univ.filter (marked n i)) ≃
      (Σ y : ↥(labels n i), Fin (e n i y.val) × Fin (deg n i y.val)))
    (outside : ∀ n i k (a : (B n k i).sections) j,
      (¬∃ y : ↥(labels n i), tag n i j = some y.val) → a.val j = 0)
    (err : ∀ n i, ↥(labels n i) → ℕ → Polynomial ℝ)
    (branch : ∀ n i (y : ↥(labels n i)),
      (∑ j ∈ Finset.range (e n i y.val), err n i y j).degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop,
        (finrank ℂ (LinearMap.range (volumeBranchRestriction (B n k i).sections
          (tag n i) y.val)) : ℝ) ≤
          (e n i y.val : ℝ) * deg n i y.val * (q i).eval (m k : ℝ) +
            (∑ j ∈ Finset.range (e n i y.val), err n i y j).eval (m k : ℝ))
    {c : ℝ} (hc : 0 < c)
    (peak : ∀ n, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      2 * c - ε < ((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) *
        finrank ℂ (A n (ψ k)) / d n) :
    let res := fun n k => LinearMap.pi fun i : J => LinearMap.pi fun j : I n =>
      ((Ideal.span ({x n i j ^ m k} : Set Γ(Z n, U n j))).restrictScalars ℂ).mkQ.comp (chart n k j)
    ∀ᶠ n in atTop, ∀ᶠ k in atTop, c <
      ((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) *
        finrank ℂ (LinearMap.ker (res (φ n) (ψ k))) / d (φ n) := by
  classical
  refine volume_sharp_atlas_joint_retained hm Z U hZ w x chart generic matching hx B
    r q bd intersection lead marked d φ ψ hφ hψ hd mass ?_ hc peak
  intro n i
  have count : (Finset.univ.filter (marked n i)).card =
      ∑ y ∈ labels n i, e n i y * deg n i y := by
    have h := Fintype.card_congr (centers n i)
    rw [Fintype.card_coe, Fintype.card_sigma] at h
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    exact h.trans (Finset.sum_attach (labels n i) (fun y => e n i y * deg n i y))
  rw [count]
  exact volume_tagged_ray_upper (fun k => (B n k i).sections) (tag n i) (labels n i)
    (e n i) (deg n i) r (q i) m (outside n i) (err n i) (branch n i)

#print axioms volume_sharp_tagged_atlas_retained
end Q473Plus.Cad
