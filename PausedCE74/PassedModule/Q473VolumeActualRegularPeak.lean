import Q473VolumeActualKernelPeak
import Q473VolumeRestrictedRay
import Q473VolumeRayBaseOrders
import Q473VolumeKernelPeakLower
import Q473VolumeRestrict
open Q473Plus.Volume AlgebraicGeometry Module Filter Topology Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

theorem marked_actual_regular_peak_lower {J : Type} [Fintype J]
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
        finrank ℂ (A n (φ k)) / d n) 
    {ι : Type}
    {X : ℕ → ∀ k, Resolution ι (m k)}
    {W : ℕ → Type} [∀ n, Field (W n)] [∀ n, Algebra ℂ (W n)]
    (hg : ∀ n k, Function.Injective (generic n k))
    [∀ n k j, IsNoetherianRing ((X n k).S j)]
    [∀ n k j, IsIntegrallyClosed ((X n k).S j)]
    (pull : ∀ n k, ↥(markedCoefficientSpace (Z n) (U n) (hZ n) (w n k) (m k) (x n))
      →ₗ[ℂ] (X n k).M)
    (incl : ∀ n, (Z n).functionField →+* W n)
    (read : ∀ n k, (X n k).M → W n)
    (unit : ∀ n, ℕ → (W n)ˣ)
    (compat : ∀ n k t, read n k (pull n k t) = (unit n k : W n) * incl n t.val)
    (hz : ∀ n k j, ((X n k).C j).z ((X n k).C j).a ≠ 0)
    (rays : ∀ n k j (P : Ideal ((X n k).S j)) [P.IsPrime], P.height ≤ 1 →

      let z := algebraMap ((X n k).S j) (Localization.AtPrime P) (((X n k).C j).z ((X n k).C j).a)
      IsUnit z ∨ ∃ (i : I n) (φ : Γ(Z n, U n i) →+* Localization.AtPrime P)
        (rep : ↥(markedCoefficientSpace (Z n) (U n) (hZ n) (w n k) (m k) (x n)) → A n k)
        (a l d N : ℕ) (coord : Fin N → Localization.AtPrime P) (v : Fin N → ℕ) (ε s : ℝ) (finite : Prop),
        (∀ t, generic n k (rep t) = t.val) ∧
        (∀ q, z ^ (a * v q) ∣ coord q) ∧ 0 < ε ∧ 0 < a ∧ 0 < s ∧
        (l : ℝ) = m k * ε ∧
        (finite → ε * ((∑ q, v q : ℕ) : ℝ) < 1 → (d : ℝ) * s = m k) ∧
        (∀ t, z ^ (l * a * (∑ q, v q) + d * a) * φ (chart n k i (rep t)) ∣
          algebraMap ((X n k).S j) (Localization.AtPrime P) ((X n k).logChart j (pull n k t))) ∧
        (ε * ((∑ q, v q : ℕ) : ℝ) < 1 →
          (if finite then (a : ℝ) < s else ε * a * ((∑ q, v q : ℕ) : ℝ) < 1) →
          ∃ b, ∃ q : Fin N, 0 < v q ∧ coord q ∣ φ (x n b i)))
    [∀ n k, FiniteDimensional ℂ (X n k).regular] :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      c - ε < ((r+1).factorial : ℝ) / (m (φ k) : ℝ)^(r+1) *
        finrank ℂ (X n (φ k)).regular / d n := by
  classical
  have ext : ∀ n k, ∃ g : ↥(markedCoefficientSpace (Z n) (U n) (hZ n) (w n k) (m k) (x n))
      →ₗ[ℂ] (X n k).regular, Function.Injective g := by
    intro n k
    refine vol473_extension_of_orders (X n k) (Z n) (U n) (hZ n) (w n k) (x n)
      (pull n k) (incl n) (read n k) (unit n k) (compat n k) (hz n k) ?_
    intro j P hp' hP
    rcases rays n k j P hP with hu | ⟨i, φ, rep, a, l, d, N, coord, vv, ε, s, finite,
      hrep, hcoord, hε, ha, hs, hl, hcorr, hpull, hbranch⟩
    · exact Or.inl hu
    refine volume_restricted_ray_local_order (Z n) (U n) (hZ n) (w n k) (m k) (x n)
      (generic n k) (chart n k) (matching n k) rep ?_ i φ _ a coord vv hcoord
      ε s finite hε ha hs _ _ (volume_ray_base_orders (m k) a l d (∑ q, vv q)
        ε s finite hs hl hcorr) hpull hbranch
    intro y
    rw [hrep y]
    exact y.property
  have lower := marked_actual_kernel_peak_lower hm Z U hZ w x chart generic matching hx B
    marked e deg F split r boundary bd intersection lead error small branch d hd mass φ hφ c peak
  intro ε hε
  filter_upwards [lower ε hε] with n hn
  filter_upwards [hn] with k hk
  obtain ⟨extension, he⟩ := ext n (φ k)
  let M := markedCoefficientSpace (Z n) (U n) (hZ n) (w n (φ k)) (m (φ k)) (x n)
  let L := LinearMap.ker (M.mkQ.comp (generic n (φ k)))
  let g : L →ₗ[ℂ] M := ((generic n (φ k)).comp L.subtype).codRestrict M (by
    intro y
    have hy := y.property
    change y.val ∈ LinearMap.ker (M.mkQ.comp (generic n (φ k))) at hy
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hy
    exact hy)
  have hi : Function.Injective (extension.comp g) := by
    intro y z h
    exact Subtype.ext (hg n (φ k) (congrArg Subtype.val (he h)))
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  exact lt_of_lt_of_le hk (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (by positivity)) (by positivity))
end Q473Plus.Cad
