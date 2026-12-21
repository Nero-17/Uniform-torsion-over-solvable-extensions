import Q473VolumePushHilbertHalf
import D08SheetHalf
import TowerGrowthBound
open Filter Topology AlgebraicGeometry Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 4000000

open scoped Classical
open Fin.CommRing in
theorem volume_sheet_push_half {ι I : Type} [Fintype ι]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {P : Type} [Group P]
    (ρ : ι → P) (eps : ι → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, ι → Equiv.Perm (D n))
    (null : ∀ i k, ρ i ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    {Comp : ℕ → ι → Type} [∀ n i, Fintype (Comp n i)]
    (e deg : ∀ n i, Comp n i → ℕ) [∀ n i x, NeZero (e n i x)]
    (E : ∀ n i, (Σ x, Fin (e n i x) × Fin (deg n i x)) ≃ D n)
    (step : ∀ n i x j k, σ n i (E n i ⟨x,j,k⟩) = E n i ⟨x,j+1,k⟩)
    (r q : ℕ) (hq : 0 < q) {φ : ℕ → ℕ} (hφ : StrictMono φ)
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
      ((∑ y ∈ discMarked (ρ i) (eps i) (e n i), e n i y * deg n i y : ℕ) : ℝ) * (boundary i).eval ((q * k : ℕ) : ℝ) + (error n i).eval ((q * k : ℕ) : ℝ))
    (C : ℕ → ℝ) (base : ℕ → ℕ)
    (err : ∀ n, ∀ᶠ k in atTop,
      |(finrank ℂ (A n k) : ℝ) - (Fintype.card (D n) : ℝ) * base (q * k)| ≤
      (Fintype.card (D n) : ℝ) * (C n * ((q * k : ℕ) : ℝ)^r))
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
    0 < ((r+1).factorial : ℝ) * c / 2 ∧ ∀ᶠ n in atTop,
      ENNReal.ofReal (((r+1).factorial : ℝ) * c / 2) ≤
      limsup (fun j : ℕ => ENNReal.ofReal
        (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular /
          (Fintype.card (D n) : ℝ))) atTop := by
  have hm : Tendsto (fun k : ℕ => q * k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k hq) tendsto_id
  let rank := fun n i => ∑ y ∈ discMarked (ρ i) (eps i) (e n i), e n i y * deg n i y
  obtain ⟨eq, mass0, _⟩ := volume_actual_generic_length ρ eps pos σ null e deg E step
  have mass (i : ι) : Tendsto (fun n => (rank n i : ℝ) / Fintype.card (D n))
      atTop (𝓝 0) := by
    apply (mass0 i).congr'
    exact Filter.Eventually.of_forall fun n => by simp only [rank, eq n i]
  refine d08_sheet_half ρ eps pos σ null e deg E step r intersection hm Y
    (cL := ((r+1).factorial : ℝ) * c) (by positivity) ?_
  intro n
  have bounded := tower_hilbert_bound (r := r) hm (fun k => ↥(Y n (q * k)).regular)
    (T n) (embed n) (p n) (degree n) (value n)
  obtain ⟨M, hM⟩ := bounded
  refine le_csInf ?_ ?_
  · exact ⟨M, hM⟩
  intro t ht
  have upper : ∀ u : ℝ, t < u → ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / ((q * k : ℕ) : ℝ)^(r+1) * finrank ℂ (Y n (q * k)).regular ≤ u := by
    intro u htu
    exact Filter.Eventually.mono ht (fun _ hk => le_trans hk htu.le)
  exact (volume_push_factorial_layer (P := fun k => ↥(Y n (q * k)).regular)
    (Z n) (W n) (hZ n) (w n) (x n) hφ q hq (chart n) (generic n) (matching n) (hg n)
    (extension n) (he n) (hx n) (B n) n r (fun j => Fintype.card (D j)) rank boundary
    intersection bd lead error small mass (hilbert n) upper (C n) base (err n) peak).1

#print axioms volume_sheet_push_half
end Q473Plus.Cad



