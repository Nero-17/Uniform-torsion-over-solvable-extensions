import Q473VolumePushFactorialLayer
import Q473VolumeAllDegreesHalf
open Filter Topology AlgebraicGeometry Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 4000000

theorem volume_push_all_half {ι I : Type} [Fintype ι]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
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
    (rank : ℕ → ι → ℕ) (boundary : ι → Polynomial ℝ) (intersection : ι → ℝ)
    (bd : ∀ i, (boundary i).natDegree ≤ r)
    (lead : ∀ i, (r.factorial : ℝ) * (boundary i).coeff r = intersection i)
    (error : ℕ → ι → Polynomial ℝ)
    (small : ∀ j i, (error j i).degree < (r : WithBot ℕ))
    (mass : ∀ i, Tendsto (fun j => (rank j i : ℝ) / Fintype.card (D j)) atTop (𝓝 0))
    (hilbert : ∀ n i, ∀ᶠ k in atTop, (finrank ℂ (B n k i).sections : ℝ) =
      (rank n i : ℝ) * (boundary i).eval ((q * k : ℕ) : ℝ) + (error n i).eval ((q * k : ℕ) : ℝ))
    (C : ℕ → ℝ) (base : ℕ → ℕ)
    (err : ∀ n, ∀ᶠ k in atTop,
      |(finrank ℂ (A n k) : ℝ) - (Fintype.card (D n) : ℝ) * base (q * k)| ≤
      (Fintype.card (D n) : ℝ) * (C n * ((q * k : ℕ) : ℝ)^r))
    {c : ℝ} (hc : 0 < c)
    (peak : Tendsto (fun k => (base (q * φ k) : ℝ) /
      ((q * φ k : ℕ) : ℝ)^(r+1)) atTop (𝓝 c))
    (bounded : ∀ n, ∃ M : ℝ, ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / ((q * k : ℕ) : ℝ)^(r+1) * finrank ℂ (Y n (q * k)).regular ≤ M) :
    0 < ((r+1).factorial : ℝ) * c / 2 ∧ ∀ᶠ n in atTop,
      ENNReal.ofReal (((r+1).factorial : ℝ) * c / 2) ≤
      limsup (fun j : ℕ => ENNReal.ofReal
        (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular /
          (Fintype.card (D n) : ℝ))) atTop := by
  have hm : Tendsto (fun k : ℕ => q * k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k hq) tendsto_id
  refine volume_all_degrees_half (D := D) r boundary intersection lead rank error small
    mass hm Y (by positivity) ?_
  intro n
  obtain ⟨M, hM⟩ := bounded n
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

#print axioms volume_push_all_half
end Q473Plus.Cad
