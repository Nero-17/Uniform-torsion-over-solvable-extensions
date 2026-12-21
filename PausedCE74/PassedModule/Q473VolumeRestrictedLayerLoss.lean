import Q473VolumeRestrict
import TowerVol24Atlas
import Q473VolumeRestrictedRay
import Q473VolumeRayBaseOrders
import Q473VolumeConstructedBoundary
open AlgebraicGeometry Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000

open scoped Classical
theorem volume_restricted_layer_loss {ι J : Type} [Fintype J]
    {m : ℕ → ℕ}
    {X : ℕ → ∀ k, Resolution ι (m k)}
    {W : ℕ → Type} [∀ n, Field (W n)] [∀ n, Algebra ℂ (W n)]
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
    (hx : ∀ n i j, x n i j ≠ 0)
    [∀ n i j, IsNoetherianRing (Fibre (x n i) j)]
    (B : ∀ n k i, BoundaryAtlas (chart n k) (x n i) (m k))
    [∀ n k i, FiniteDimensional ℂ (B n k i).sections]
    [∀ n k, FiniteDimensional ℂ (X n k).regular] :
    ∀ n k,
      finrank ℂ (A n k) ≤ finrank ℂ (X n k).regular +
        m k * ∑ i, finrank ℂ (B n k i).sections ∧
      finrank ℂ (LinearMap.ker (LinearMap.pi fun i : J =>
        LinearMap.pi fun j : I n =>
          ((Ideal.span ({x n i j ^ m k} : Set Γ(Z n, U n j))).restrictScalars ℂ).mkQ.comp
            (chart n k j))) ≤ finrank ℂ (X n k).regular := by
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
  intro n k
  obtain ⟨extension, he⟩ := ext n k
  refine ⟨marked_atlas_cost (Z n) (U n) (hZ n) (w n k) (m k) (x n) (chart n k)
    (generic n k) (matching n k) (hg n k) extension he (hx n) (B n k), ?_⟩
  rw [← volume_restriction_same_kernel (Z n) (U n) (hZ n) (w n k) (m k) (x n)
    (generic n k) (chart n k) (matching n k)]
  let M := markedCoefficientSpace (Z n) (U n) (hZ n) (w n k) (m k) (x n)
  let L := LinearMap.ker (M.mkQ.comp (generic n k))
  let g : L →ₗ[ℂ] M := ((generic n k).comp L.subtype).codRestrict M (by
    intro y
    have hy := y.property
    change y.val ∈ LinearMap.ker (M.mkQ.comp (generic n k)) at hy
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hy
    exact hy)
  suffices hi : Function.Injective (extension.comp g) from LinearMap.finrank_le_finrank_of_injective hi
  intro y z h
  exact Subtype.ext (hg n k (congrArg Subtype.val (he h)))

end Q473Plus.Cad

