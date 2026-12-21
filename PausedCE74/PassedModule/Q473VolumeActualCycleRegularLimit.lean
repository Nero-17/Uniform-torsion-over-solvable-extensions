import Q473VolumeActualRegularPeak
import Q473VolumeActualGenericLength
import Q473VolumeTwoSidedCofinalPeak
open Q473Plus.Volume AlgebraicGeometry Module Filter Topology Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 450000
open Fin.CommRing in
theorem volume_actual_cycle_regular_limit {J P : Type} [Fintype J] [Group P]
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
    (error : ∀ n i, C n i → Polynomial ℝ)
    (small : ∀ n i y, y ∈ discMarked (ρ i) (eps i) (e n i) → (error n i y).degree < (r : WithBot ℕ))
    (branch : ∀ n i y, y ∈ discMarked (ρ i) (eps i) (e n i) → ∀ᶠ k in atTop,
      (finrank ℂ (F n i k y) : ℝ) = ((e n i y * deg n i y : ℕ) : ℝ) *
      (boundary i).eval (m k : ℝ) + (error n i y).eval (m k : ℝ))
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
  obtain ⟨eq, mass, _⟩ := volume_actual_generic_length ρ eps pos σ null e deg E step
  have cost (i : J) : Tendsto (fun n =>
      ((∑ y ∈ discMarked (ρ i) (eps i) (e n i), e n i y * deg n i y : ℕ) : ℝ) /
        Fintype.card (D n)) atTop (𝓝 0) := by
    apply (mass i).congr'
    exact Eventually.of_forall fun n =>
      congrArg (fun x : ℕ => (x : ℝ) / Fintype.card (D n)) (eq n i)
  have peak (n : ℕ) (ε : ℝ) (hε : 0 < ε) :=
    (volume_two_sided_cofinal_peak (D := D n) (H := H) (A := A n) (S := S n)
      r m φ hφ (bounds n) (smallSupport n) base ε hε).mono fun _ hk => hk.1
  have h := marked_actual_regular_peak_lower (X := fun n k => Y n (m k))
    hm Z U hZ w x chart generic matching hx B
    (fun n i => discMarked (ρ i) (eps i) (e n i)) e deg F split r boundary bd
    intersection lead error small branch (fun n => Fintype.card (D n))
    (fun n => Fintype.card_pos) cost φ hφ c peak hg pull incl read unit compat hz rays
  have hlim : Tendsto ENNReal.ofReal (𝓝[<] c) (𝓝 (ENNReal.ofReal c)) :=
    ENNReal.continuous_ofReal.continuousWithinAt
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h (c-b) (sub_pos.mpr (show b < c from hb))] with n hn
  apply le_sInf
  intro t ht
  change ∀ᶠ j : ℕ in atTop, ENNReal.ofReal
    (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular /
      (Fintype.card (D n) : ℝ)) ≤ t at ht
  obtain ⟨k, hk, hu⟩ := (hn.and ((hm.comp hφ).eventually ht)).exists
  rw [sub_sub_cancel] at hk
  exact (ENNReal.ofReal_le_ofReal hk.le).trans hu

#print axioms volume_actual_cycle_regular_limit
end Q473Plus.Cad
