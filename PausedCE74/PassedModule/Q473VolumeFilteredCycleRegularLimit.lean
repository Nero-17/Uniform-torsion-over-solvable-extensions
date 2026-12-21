import Q473VolumeActualCycleRegularLimit
import Q473VolumeBranchHilbertFiltration
open Q473Plus.Volume AlgebraicGeometry Module Filter Topology Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 450000
open Fin.CommRing in
theorem volume_filtered_cycle_regular_limit {J P : Type} [Fintype J] [Group P]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (ρ : J → P) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, J → Equiv.Perm (D n))
    (null : ∀ i k, ρ i ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i x, NeZero (e n i x)]
    (E : ∀ n i, (Σ x, Fin (e n i x) × Fin (deg n i x)) ≃ D n)
    (step : ∀ n i x j k, σ n i (E n i ⟨x,j,k⟩) = E n i ⟨x,j+1,k⟩)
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
    (F : ∀ n i, ℕ → C n i → Type) [∀ n i k y, AddCommGroup (F n i k y)]
    [∀ n i k y, Module ℂ (F n i k y)] [∀ n i k y, FiniteDimensional ℂ (F n i k y)]
    (split : ∀ n i, ∀ᶠ k in atTop, Nonempty ((B n k i).sections ≃ₗ[ℂ]
      (∀ y : ↥(discMarked (ρ i) (eps i) (e n i)), F n i k y.val)))
    (r : ℕ) (boundary : J → Polynomial ℝ) (bd : ∀ i, (boundary i).natDegree ≤ r)
    (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (boundary i).coeff r = intersection i)
    (err : ∀ n i, C n i → ℕ → Polynomial ℝ)
    (low : ∀ n i y, y ∈ discMarked (ρ i) (eps i) (e n i) →
      ∀ j < e n i y, (err n i y j).degree < (r : WithBot ℕ))
    (filtered : ∀ n i y, y ∈ discMarked (ρ i) (eps i) (e n i) →
      ∀ᶠ k in atTop, ∃ v : ℕ → ℕ, v 0 = 0 ∧ v (e n i y) = finrank ℂ (F n i k y) ∧
        ∀ j < e n i y, (v (j+1) : ℝ) = v j + ((deg n i y : ℝ) * (boundary i).eval (m k : ℝ) +
          (err n i y j).eval (m k : ℝ)))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (c : ℝ)
    {H : ℕ → Type} [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)]
    {S : ℕ → ℕ → Type} [∀ n k, AddCommGroup (S n k)] [∀ n k, Module ℂ (S n k)]
    (bounds : ∀ n, ∀ᶠ k in atTop, ∃ lo hi : ℕ,
      Fintype.card (D n) * lo ≤ finrank ℂ (A n k) ∧
      finrank ℂ (A n k) ≤ Fintype.card (D n) * hi ∧
      finrank ℂ (H k) ≤ lo + finrank ℂ (S n k) ∧
      hi ≤ finrank ℂ (H k) + finrank ℂ (S n k))
    (smallSupport : ∀ n, Tendsto (fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      finrank ℂ (S n k)) atTop (𝓝 0))
    (base : Tendsto (fun k => ((r+1).factorial : ℝ) /
      (m (φ k) : ℝ)^(r+1) * finrank ℂ (H (φ k))) atTop (𝓝 c))
    {ι : Type} (Y : ℕ → ∀ j, Resolution ι j)
    {W : ℕ → Type} [∀ n, Field (W n)] [∀ n, Algebra ℂ (W n)]
    (hg : ∀ n k, Function.Injective (generic n k))
    [∀ n k j, IsNoetherianRing ((Y n (m k)).S j)]
    [∀ n k j, IsIntegrallyClosed ((Y n (m k)).S j)]
    (pull : ∀ n k, ↥(markedCoefficientSpace (Z n) (U n) (hZ n) (w n k) (m k) (x n))
      →ₗ[ℂ] (Y n (m k)).M)
    (incl : ∀ n, (Z n).functionField →+* W n)
    (read : ∀ n k, (Y n (m k)).M → W n)
    (unit : ∀ n, ℕ → (W n)ˣ)
    (compat : ∀ n k t, read n k (pull n k t) = (unit n k : W n) * incl n t.val)
    (hz : ∀ n k j, ((Y n (m k)).C j).z ((Y n (m k)).C j).a ≠ 0)
    (rays : ∀ n k j (P : Ideal ((Y n (m k)).S j)) [P.IsPrime], P.height ≤ 1 →

      let z := algebraMap ((Y n (m k)).S j) (Localization.AtPrime P) (((Y n (m k)).C j).z ((Y n (m k)).C j).a)
      IsUnit z ∨ ∃ (i : I n) (φ : Γ(Z n, U n i) →+* Localization.AtPrime P)
        (rep : ↥(markedCoefficientSpace (Z n) (U n) (hZ n) (w n k) (m k) (x n)) → A n k)
        (a l d N : ℕ) (coord : Fin N → Localization.AtPrime P) (v : Fin N → ℕ) (ε s : ℝ) (finite : Prop),
        (∀ t, generic n k (rep t) = t.val) ∧
        (∀ q, z ^ (a * v q) ∣ coord q) ∧ 0 < ε ∧ 0 < a ∧ 0 < s ∧
        (l : ℝ) = m k * ε ∧
        (finite → ε * ((∑ q, v q : ℕ) : ℝ) < 1 → (d : ℝ) * s = m k) ∧
        (∀ t, z ^ (l * a * (∑ q, v q) + d * a) * φ (chart n k i (rep t)) ∣
          algebraMap ((Y n (m k)).S j) (Localization.AtPrime P) ((Y n (m k)).logChart j (pull n k t))) ∧
        (ε * ((∑ q, v q : ℕ) : ℝ) < 1 →
          (if finite then (a : ℝ) < s else ε * a * ((∑ q, v q : ℕ) : ℝ) < 1) →
          ∃ b, ∃ q : Fin N, 0 < v q ∧ coord q ∣ φ (x n b i)))
    [∀ n k, FiniteDimensional ℂ (Y n (m k)).regular] :
    ENNReal.ofReal c ≤ liminf (fun n : ℕ => limsup (fun j : ℕ => ENNReal.ofReal
      (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular /
        (Fintype.card (D n) : ℝ))) atTop) atTop := by
  have h (n : ℕ) (i : J) (y : C n i) (hy : y ∈ discMarked (ρ i) (eps i) (e n i)) :=
    volume_branch_hilbert_filtration (e n i y) (deg n i y) r m (boundary i)
      (err n i y) (fun k => F n i k y) (low n i y hy) (filtered n i y hy)
  exact volume_actual_cycle_regular_limit (H := H) (S := S)
    ρ eps pos σ null e deg E step hm Z U hZ w x chart generic matching hx B F split
    r boundary bd intersection lead (fun n i y => ∑ j ∈ Finset.range (e n i y), err n i y j)
    (fun n i y hy => (h n i y hy).1) (fun n i y hy => (h n i y hy).2)
    φ hφ c bounds smallSupport base Y hg pull incl read unit compat hz rays

#print axioms volume_filtered_cycle_regular_limit
end Q473Plus.Cad
