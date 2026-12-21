import Q473VolumeTensorSheetPushHalf
import Q473VolumeCoverTwistError
import Q473VolumeGroupedSheetPushHalf
import Q473VolumeCenterCycleGlue
import Q473VolumeTensorCenters
open Filter Topology AlgebraicGeometry Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 4000000

open scoped Classical
open Fin.CommRing in
theorem volume_tensor_cleared_peak {ι I : Type} [Fintype ι]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {P : Type} [Group P]
    (ρ : ι → P) (eps : ι → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, ι → Equiv.Perm (D n))
    (null : ∀ i k, ρ i ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    {Comp : ℕ → ι → Type} [∀ n i, Fintype (Comp n i)]
    (e : ∀ n i, Comp n i → ℕ) [∀ n i x, NeZero (e n i x)]
    {R K : ι → Type} [∀ i, CommRing (R i)] [∀ i, Field (K i)]
    [∀ i, Algebra (R i) (K i)] [∀ i, Algebra (R i) ℂ]
    {M U BranchIndex : ∀ n i, Comp n i → Type}
    [∀ n i c, CommRing (M n i c)] [∀ n i c, Algebra (R i) (M n i c)]
    [∀ n i c, AddCommGroup (U n i c)] [∀ n i c, Module (K i) (U n i c)]
    
    [∀ n i c, Fintype (TensorProduct (R i) ℂ (M n i c) →ₐ[ℂ] ℂ)] [∀ n i c, Fintype (BranchIndex n i c)]
    (basis : ∀ n i c, Module.Basis (BranchIndex n i c) (R i) (M n i c))
    (fgen : ∀ n i c, TensorProduct (R i) (K i) (M n i c) ≃ₗ[K i] U n i c)
    (separate : ∀ n i c (u : TensorProduct (R i) ℂ (M n i c)), (∀ p : TensorProduct (R i) ℂ (M n i c) →ₐ[ℂ] ℂ, p u = 0) → u = 0)
    (center : ∀ n i, D n → Σ c, (TensorProduct (R i) ℂ (M n i c) →ₐ[ℂ] ℂ))
    (localChart : ∀ n i c (a : TensorProduct (R i) ℂ (M n i c) →ₐ[ℂ] ℂ),
      Fin (e n i c) ≃ {s // center n i s = ⟨c,a⟩})
    (turn : ∀ n i c a j, σ n i (localChart n i c a j).val =
      (localChart n i c a (j+1)).val)
    (r q : ℕ) (hq : 0 < q) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (ε : ℚ) (a : ℕ)
    (clear : ∀ k : ℕ, a ∣ q * k ∧ ε.den ∣ q * k ∧
      ∀ i, orderOf (ρ i) ≠ 0 → orderOf (ρ i) ∣ q * k)
    (Y : ℕ → ∀ j, Resolution I j)
    [∀ n k, FiniteDimensional ℂ (Y n (q * k)).regular]
    (Z : ℕ → Scheme.{0}) [∀ n, AlgebraicGeometry.IsIntegral (Z n)]
    [∀ n, Algebra ℂ (Z n).functionField]
    {J : ℕ → Type} [∀ n, Finite (J n)]
    (W : ∀ n, J n → (Z n).Opens) [∀ n j, Nonempty (W n j)]
    [∀ n j, Algebra ℂ Γ(Z n, W n j)]
    (hZ : ∀ n j (z : ℂ), (Z n).germToFunctionField (W n j)
      (algebraMap ℂ Γ(Z n, W n j) z) = algebraMap ℂ (Z n).functionField z)
    (w : ∀ n, ℕ → J n → (Z n).functionFieldˣ) (x : ∀ n, ι → ∀ j, Γ(Z n, W n j))
    {A : ℕ → ℕ → Type} [∀ n k, AddCommGroup (A n k)] [∀ n k, Module ℂ (A n k)]
    [∀ n k, FiniteDimensional ℂ (A n k)]
    (chart : ∀ n k j, A n k →ₗ[ℂ] Γ(Z n, W n j))
    (generic : ∀ n k, A n k →ₗ[ℂ] (Z n).functionField)
    (matching : ∀ n k t j, genericSection (Z n) (W n) (w n k) j (hZ n j)
      (chart n k j t) = generic n k t)
    (hg : ∀ n k, Function.Injective (generic n k))
    (extension : ∀ n k, ↥(markedCoefficientSpace (Z n) (W n) (hZ n) (w n k) (q * k) (x n))
      →ₗ[ℂ] (Y n (q * k)).regular)
    (he : ∀ n k, Function.Injective (extension n k))
    (hx : ∀ n v i, x n v i ≠ 0)
    [∀ n v i, IsNoetherianRing (Fibre (x n v) i)]
    (B : ∀ n k v, BoundaryAtlas (chart n k) (x n v) (q * k))
    [∀ n k v, FiniteDimensional ℂ (B n k v).sections]
     (boundary : ι → Polynomial ℝ) (intersection : ι → ℝ)
    (bd : ∀ i, (boundary i).natDegree ≤ r)
    (lead : ∀ i, (r.factorial : ℝ) * (boundary i).coeff r = intersection i)
    (error : ℕ → ι → Polynomial ℝ)
    (small : ∀ j i, (error j i).degree < (r : WithBot ℕ))
    (hilbert : ∀ n i, ∀ᶠ k in atTop, (finrank ℂ (B n k i).sections : ℝ) =
      ((∑ y ∈ discMarked (ρ i) (eps i) (e n i), e n i y * finrank (K i) (U n i y) : ℕ) : ℝ) * (boundary i).eval ((q * k : ℕ) : ℝ) + (error n i).eval ((q * k : ℕ) : ℝ))
    (C : ℕ → ℝ) (base : ℕ → ℕ)
    {R₀ M₀ F₀ I₀ : ℕ → Type} {K₀ : Type} [Field K₀]
    [∀ n, CommRing (R₀ n)] [∀ n, Algebra (R₀ n) K₀] [∀ n, Algebra (R₀ n) ℂ]
    [∀ n, AddCommGroup (M₀ n)] [∀ n, Module (R₀ n) (M₀ n)]
    [∀ n, AddCommGroup (F₀ n)] [∀ n, Module K₀ (F₀ n)] [∀ n, Fintype (I₀ n)]
    (frame : ∀ n, Module.Basis (I₀ n) (R₀ n) (M₀ n))
    (coverGen : ∀ n, TensorProduct (R₀ n) K₀ (M₀ n) ≃ₗ[K₀] F₀ n)
    (coverPt : ∀ n, TensorProduct (R₀ n) ℂ (M₀ n) ≃ₗ[ℂ] (D n → ℂ))
    {H : ℕ → Type} [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)]
    [∀ k, FiniteDimensional ℂ (H k)]
    (baseDim : ∀ k, finrank ℂ (H k) = base (q * k))
    {L P₁ S : ℕ → ℕ → Type}
    [∀ n k, AddCommGroup (L n k)] [∀ n k, Module ℂ (L n k)] [∀ n k, FiniteDimensional ℂ (L n k)]
    [∀ n k, AddCommGroup (P₁ n k)] [∀ n k, Module ℂ (P₁ n k)] [∀ n k, FiniteDimensional ℂ (P₁ n k)]
    [∀ n k, AddCommGroup (S n k)] [∀ n k, Module ℂ (S n k)] [∀ n k, FiniteDimensional ℂ (S n k)]
    (left : ∀ n, ∀ᶠ k in atTop, ∃ f : (I₀ n → L n k) →ₗ[ℂ] A n k, Function.Injective f)
    (right : ∀ n, ∀ᶠ k in atTop, ∃ f : A n k →ₗ[ℂ] (I₀ n → P₁ n k), Function.Injective f)
    (minus : ∀ n, ∀ᶠ k in atTop, ∃ f : H k →ₗ[ℂ] S n k, Nonempty (LinearMap.ker f ≃ₗ[ℂ] L n k))
    (plus : ∀ n, ∀ᶠ k in atTop, ∃ f : P₁ n k →ₗ[ℂ] S n k, Nonempty (LinearMap.ker f ≃ₗ[ℂ] H k))
    (bound : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (S n k) : ℝ) ≤ C n * ((q * k : ℕ) : ℝ)^r)
    {c : ℝ} (hc : 0 < c)
    (peak : Tendsto (fun k => (base (q * φ k) : ℝ) /
      ((q * φ k : ℕ) : ℝ)^(r+1)) atTop (𝓝 c))
    (T : ℕ → ℕ → Type) [∀ n k, AddCommGroup (T n k)] [∀ n k, Module ℂ (T n k)]
    [∀ n k, FiniteDimensional ℂ (T n k)]
    (embed : ∀ n, ∀ᶠ k in atTop, ∃ f : ↥(Y n (q * k)).regular →ₗ[ℂ] T n k,
      Function.Injective f)
    (p : ℕ → Polynomial ℝ) (degree : ∀ n, (p n).natDegree ≤ r + 1)
    (value : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (T n k) : ℝ) =
      (p n).eval ((q * k : ℕ) : ℝ)) :
    StrictMono (fun k => q * φ k) ∧
    (∀ k, a ∣ q * φ k ∧ ε.den ∣ q * φ k ∧
      ∀ i, orderOf (ρ i) ≠ 0 → orderOf (ρ i) ∣ q * φ k) ∧
    Tendsto (fun k => ((r+1).factorial : ℝ) *
      ((base (q * φ k) : ℝ) / ((q * φ k : ℕ) : ℝ)^(r+1)))
      atTop (𝓝 (((r+1).factorial : ℝ) * c)) ∧
    (∀ n, finrank K₀ (F₀ n) = Fintype.card (D n)) ∧
    0 < ((r+1).factorial : ℝ) * c / 2 ∧
    ENNReal.ofReal (((r+1).factorial : ℝ) * c / 2) ≤
      liminf (fun n : ℕ => limsup (fun j : ℕ => ENNReal.ofReal
        (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular /
          (finrank K₀ (F₀ n) : ℝ))) atTop) atTop := by
  have cost := fun n => volume_cover_twist_normalized_error (frame n) (coverGen n)
    (coverPt n) (left n) (right n) (minus n) (plus n) (fun k => q * k) r (C n) (bound n)
  have err := fun n => (cost n).2
  simp only [baseDim] at err
  obtain ⟨positive, half⟩ := volume_tensor_sheet_push_half (Comp := Comp) (R := R) (K := K) (M := M) (U := U) (L := BranchIndex)
    ρ eps pos σ null e basis fgen separate center localChart turn r q hq hφ Y Z W hZ w x
    chart generic matching hg extension he hx B boundary intersection bd lead error small
    hilbert C base err hc peak T embed p degree value
  refine ⟨fun _ _ h => Nat.mul_lt_mul_of_pos_left (hφ h) hq, fun k => clear (φ k),
    peak.const_mul _, fun n => (cost n).1, positive, ?_⟩
  have h := liminf_le_liminf half
  have same : ∀ n, finrank K₀ (F₀ n) = Fintype.card (D n) := fun n => (cost n).1
  simpa only [liminf_const, same] using h

#print axioms volume_tensor_cleared_peak
end Q473Plus.Cad
