import Q473VolumeFieldLayer
import Q473VolumeKernelArbitrary
import Q473VolumeLayerEmbedding
import Q473VolumeActualKernelPeak
import Q473VolumeRestrictedRay
import Q473VolumeRayBaseOrders
import Q473VolumeKernelPeakLower
import Q473VolumeRestrict
open Q473Plus.Volume AlgebraicGeometry Module Filter Topology Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

theorem marked_field_arbitrary_liminf {J : Type} [Fintype J]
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
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (mass : ∀ i, Tendsto (fun n =>
      ((∑ y ∈ marked n i, e n i y * deg n i y : ℕ) : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (c : ℝ) (hc : 0 < c)
    (peak : ∀ n, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      c - ε < ((r+1).factorial : ℝ) / (m (φ k) : ℝ)^(r+1) *
        finrank ℂ (A n (φ k)) / Fintype.card (D n))
    {ι : Type} (Y : ℕ → ∀ j, Resolution ι j)
    {W : ℕ → Type} [∀ n, Field (W n)] [∀ n, Algebra ℂ (W n)]
    (hg : ∀ n k, Function.Injective (generic n k))
    [∀ n k j, IsNoetherianRing ((Y n (m k)).S j)]
    [∀ n k j, IsIntegrallyClosed ((Y n (m k)).S j)]
    (σ : ∀ n, (Z n).functionField ≃ₐ[ℂ] W n)
    (read : ∀ n k, (Y n (m k)).M →ₗ[ℂ] W n)
    (hr : ∀ n k, Function.Injective (read n k))
    (unit : ∀ n, ℕ → (W n)ˣ)
    (mem : ∀ n k (t : ↥(markedCoefficientSpace (Z n) (U n) (hZ n) (w n k) (m k) (x n))),
      (unit n k : W n) * σ n t.val ∈ LinearMap.range (read n k))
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
          algebraMap ((Y n (m k)).S j) (Localization.AtPrime P) ((Y n (m k)).logChart j (volume_field_pull _ (σ n) (unit n k) (read n k) (hr n k) (mem n k) t))) ∧
        (ε * ((∑ q, v q : ℕ) : ℝ) < 1 →
          (if finite then (a : ℝ) < s else ε * a * ((∑ q, v q : ℕ) : ℝ) < 1) →
          ∃ b, ∃ q : Fin N, 0 < v q ∧ coord q ∣ φ (x n b i)))
    [∀ n k, FiniteDimensional ℂ (Y n (m k)).regular] :
    0 < liminf (fun n : ℕ => limsup (fun j : ℕ => ENNReal.ofReal
        (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) *
          finrank ℂ (Y n j).regular / Fintype.card (D n))) atTop) atTop := by
  classical
  have emb := volume_field_layer_embedding (X := fun n k => Y n (m k)) (W := W)
    Z U hZ w x chart generic matching hg σ read hr unit mem hz rays hx B
  choose extension inj using emb
  let f := fun n k => LinearMap.pi fun v : J => LinearMap.pi fun j : I n =>
    ((Ideal.span ({x n v j ^ m k} : Set Γ(Z n, U n j))).restrictScalars ℂ).mkQ.comp (chart n k j)
  have loss := marked_total_local_loss hm Z U hZ w x chart generic matching hx B
    marked e deg F split r boundary bd intersection lead error small branch
    (fun n => Fintype.card (D n)) (fun _ => Fintype.card_pos) mass
  exact volume_kernel_arbitrary_cover_liminf (D := D) A _ f r m φ hm hφ Y
    extension inj c hc peak loss
end Q473Plus.Cad

