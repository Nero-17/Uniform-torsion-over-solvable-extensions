import Q473VolumeBranchLocal
import Q473VolumeFactorialLoss
open AlgebraicGeometry Module Filter Topology Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

theorem marked_total_local_loss {J : Type} [Fintype J]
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
      ((∑ y ∈ marked n i, e n i y * deg n i y : ℕ) : ℝ) / d n) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      let f := LinearMap.pi fun v : J => LinearMap.pi fun j : I n =>
        ((Ideal.span ({x n v j ^ m k} : Set Γ(Z n, U n j))).restrictScalars ℂ).mkQ.comp (chart n k j)
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (LinearMap.range f) / d n < ε := by
  classical
  let rank := fun n i => ∑ y ∈ marked n i, e n i y * deg n i y
  let err := fun n i => ∑ y ∈ marked n i, error n i y
  have low (n : ℕ) (i : J) : (err n i).degree < (r : WithBot ℕ) :=
    (marked_branch_compare (marked n i) (e n i) (deg n i) m
      (fun k => ↥(B n k i).sections) (F n i) (split n i) r
      (boundary i) (error n i) (small n i) (branch n i)).1
  have loss := (volume_boundary_factorial_loss r boundary intersection lead rank err low d mass).2
  intro ε hε
  filter_upwards [loss.eventually (gt_mem_nhds hε)] with n hn
  have hdn : (0 : ℝ) < d n := by exact_mod_cast hd n
  have ht := (div_lt_iff₀ hdn).mp hn
  have he (i : J) := Polynomial.coeff_eq_zero_of_degree_lt (low n i)
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, he, add_zero] at ht
  have h := marked_branch_local_rank (Z n) (U n) (hZ n) (w n) hm (x n)
    (chart n) (generic n) (matching n) (hx n) (B n) (marked n) (e n) (deg n)
    (F n) (split n) r boundary bd (error n) (small n) (branch n) (ε * d n) ht
  filter_upwards [h] with k hk
  exact (div_lt_iff₀ hdn).mpr hk

end Q473Plus.Cad
