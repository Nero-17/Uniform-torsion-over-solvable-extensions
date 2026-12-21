import Q473VolumeConstructedBoundary
import Q473VolumeAllDegrees
open AlgebraicGeometry Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000

open scoped Classical
open Fin.CommRing in
theorem d07_volume_common_multiples {ι J : Type} [Fintype J]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {P : Type} [Group P] (ρ : J → P) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, J → Equiv.Perm (D n))
    (null : ∀ i k, ρ i ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i x, NeZero (e n i x)]
    (E : ∀ n i, (Σ x, Fin (e n i x) × Fin (deg n i x)) ≃ D n)
    (step : ∀ n i x j k, σ n i (E n i ⟨x,j,k⟩) = E n i ⟨x,j+1,k⟩)
    {r : ℕ} (period : ℕ) (positivePeriod : 0 < period)
    (Y : ℕ → ∀ j, Resolution ι j)
    {W : ℕ → Type} [∀ n, Field (W n)] [∀ n, Algebra ℂ (W n)]
    {v : ℕ → ℝ} (charts : ∀ n, RegularSectionCharts r (fun k => period * (k + 1)) (fun k => Y n (period * (k + 1))) (W n) (v n))
    (upper : ∀ n, ∀ t : ℝ, v n < t → ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / ((period * (k + 1) : ℕ) : ℝ)^(r+1) * finrank ℂ (Y n (period * (k + 1))).regular ≤ t)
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
    (extension : ∀ n k, ↥(markedCoefficientSpace (Z n) (U n) (hZ n) (w n k) (period * (k + 1)) (x n))
      →ₗ[ℂ] (Y n (period * (k + 1))).regular)
    (he : ∀ n k, Function.Injective (extension n k))
    (hx : ∀ n i j, x n i j ≠ 0)
    [∀ n i j, IsNoetherianRing (Fibre (x n i) j)]
    (B : ∀ n k i, BoundaryAtlas (chart n k) (x n i) (period * (k + 1)))
    [∀ n k i, FiniteDimensional ℂ (B n k i).sections]
    {K : Type} [Field K] [Algebra ℂ K]
    [∀ n, Algebra K ((Z n).functionField)] 
    {H : ℕ → Type} [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)]
    [∀ k, FiniteDimensional ℂ (H k)]
    {R S : ℕ → ℕ → Type}
    [∀ n k, AddCommGroup (R n k)] [∀ n k, Module ℂ (R n k)]
    [∀ n k, FiniteDimensional ℂ (R n k)]
    [∀ n k, AddCommGroup (S n k)] [∀ n k, Module ℂ (S n k)]
    [∀ n k, FiniteDimensional ℂ (S n k)]
    (b : ∀ n, D n → (Z n).functionField) (ind : ∀ n, LinearIndependent K (b n))
    (base : ∀ k, H k →ₗ[ℂ] K) (inj : ∀ k, Function.Injective (base k))
    (t : ∀ n k, H k →ₗ[ℂ] R n k) 
    (lift : ∀ n k, D n → (LinearMap.ker (t n k)) →ₗ[ℂ] A n k)
    (clear : ∀ n k i u, generic n k (lift n k i u) = base k u.val • b n i)
    (emb : ∀ n, ∀ᶠ k in atTop, ∃ f : R n k →ₗ[ℂ] S n k, Function.Injective f)
    (q : ℕ → Polynomial ℝ) (qdeg : ∀ n, (q n).natDegree ≤ r)
    (hilb : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (S n k) : ℝ) = (q n).eval ((period * (k + 1) : ℕ) : ℝ))
    (T : ℕ → Type) [∀ k, AddCommGroup (T k)] [∀ k, Module ℂ (T k)]
    [∀ k, FiniteDimensional ℂ (T k)]
    (embed : ∀ᶠ k in atTop, ∃ f : H k →ₗ[ℂ] T k, Function.Injective f)
    (hp : Polynomial ℝ) (hd : hp.natDegree ≤ r + 1)
    (ht : ∀ᶠ k in atTop, (finrank ℂ (T k) : ℝ) = hp.eval ((period * (k + 1) : ℕ) : ℝ))
    (positive : 0 < sInf {z : ℝ | ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / ((period * (k + 1) : ℕ) : ℝ)^(r+1) * finrank ℂ (H k) ≤ z})
    (boundary : J → Polynomial ℝ)
    (bd : ∀ i, (boundary i).natDegree ≤ r)
    (rank : ℕ → J → ℕ)
    (genericLength : ∀ n i, rank n i =
      ∑ y ∈ discMarked (ρ i) (eps i) (e n i), e n i y * deg n i y)
    (error : ℕ → J → Polynomial ℝ)
    (small : ∀ n i, (error n i).degree < (r : WithBot ℕ))
    (compare : ∀ n i, ∀ᶠ k in atTop,
      (finrank ℂ (B n k i).sections : ℝ) =
        (rank n i : ℝ) * (boundary i).eval ((period * (k + 1) : ℕ) : ℝ) + (error n i).eval ((period * (k + 1) : ℕ) : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ENNReal.ofReal c ≤
      limsup (fun j : ℕ => ENNReal.ofReal
        (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular /
          (Fintype.card (D n) : ℝ))) atTop := by
  have hm : Tendsto (fun k : ℕ => period * (k + 1)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with k hk
    exact (hk.trans (Nat.le_succ k)).trans (Nat.le_mul_of_pos_left _ positivePeriod)
  have h := volume_constructed_boundary_peak (C := C) (X := fun n k => Y n (period * (k + 1)))
    ρ eps pos σ null e deg E step hm charts upper Z U hZ w x chart generic matching
    hg extension he hx B b ind base inj t lift clear emb q qdeg hilb T embed hp hd ht
    positive boundary bd rank genericLength error small compare
  apply all_degrees_common_lower (v := fun n => limsup (fun j : ℕ => ENNReal.ofReal
    (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular /
      (Fintype.card (D n) : ℝ))) atTop)
  apply h.trans_le
  apply liminf_le_liminf
  filter_upwards with n
  exact peak_le_full_limsup hm
    (fun k => ((r+1).factorial : ℝ) / ((period * (k + 1) : ℕ) : ℝ)^(r+1) * finrank ℂ (Y n (period * (k + 1))).regular)
    (fun j : ℕ => ((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular)
    (fun k => by positivity) (fun _ => le_rfl) (Fintype.card (D n) : ℝ) (by positivity)

#print axioms d07_volume_common_multiples
end Q473Plus.Cad


