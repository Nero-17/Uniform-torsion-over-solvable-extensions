import Q473VolumeKernelPeakLower
import Q473VolumeRestrict
open AlgebraicGeometry Module Filter Topology Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

theorem marked_actual_kernel_peak_lower {J : Type} [Fintype J]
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
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (marked : ∀ n i, Finset (C n i)) (e deg : ∀ n i, C n i → ℕ)
    (F : ∀ n i, ℕ → C n i → Type) [∀ n i k y, AddCommGroup (F n i k y)]
    [∀ n i k y, Module ℂ (F n i k y)] [∀ n i k y, FiniteDimensional ℂ (F n i k y)]
    (split : ∀ n i, ∀ᶠ k in atTop, Nonempty ((B n k i).sections ≃ₗ[ℂ]
      (∀ y : ↥(marked n i), F n i k y.val)))
    (r : ℕ) (boundary : J → Polynomial ℝ) (bd : ∀ i, (boundary i).natDegree ≤ r)
    (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (boundary i).coeff r = intersection i)
    (error : ∀ n i, C n i → Polynomial ℝ)
    (small : ∀ n i y, y ∈ marked n i → (error n i y).degree < (r : WithBot ℕ))
    (branch : ∀ n i y, y ∈ marked n i → ∀ᶠ k in atTop,
      (finrank ℂ (F n i k y) : ℝ) = ((e n i y * deg n i y : ℕ) : ℝ) *
      (boundary i).eval (m k : ℝ) + (error n i y).eval (m k : ℝ))
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (mass : ∀ i, Tendsto (fun n =>
      ((∑ y ∈ marked n i, e n i y * deg n i y : ℕ) : ℝ) / d n) atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (c : ℝ)
    (peak : ∀ n, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      c - ε < ((r+1).factorial : ℝ) / (m (φ k) : ℝ)^(r+1) *
        finrank ℂ (A n (φ k)) / d n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      c - ε < ((r+1).factorial : ℝ) / (m (φ k) : ℝ)^(r+1) *
        finrank ℂ (LinearMap.ker ((markedCoefficientSpace (Z n) (U n) (hZ n)
          (w n (φ k)) (m (φ k)) (x n)).mkQ.comp (generic n (φ k)))) / d n := by
  classical
  let f := fun n k => LinearMap.pi fun v : J => LinearMap.pi fun j : I n =>
    ((Ideal.span ({x n v j ^ m k} : Set Γ(Z n, U n j))).restrictScalars ℂ).mkQ.comp (chart n k j)
  have loss := marked_total_local_loss hm Z U hZ w x chart generic matching hx B
    marked e deg F split r boundary bd intersection lead error small branch d hd mass
  have lower := volume_kernel_lower_on_peak A _ (fun n k => ↥(LinearMap.ker (f n k)))
    f (fun _ _ => LinearMap.id) (fun _ _ => Function.injective_id)
    r m d φ hφ c peak loss
  intro ε hε
  filter_upwards [lower ε hε] with n hn
  filter_upwards [hn] with k hk
  rw [volume_restriction_same_kernel (Z n) (U n) (hZ n) (w n (φ k)) (m (φ k))
    (x n) (generic n (φ k)) (chart n (φ k)) (matching n (φ k))]
  exact hk

end Q473Plus.Cad
