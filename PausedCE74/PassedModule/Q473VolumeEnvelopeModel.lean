import Q473VolumeEnvelopeAllMultiples
import TowerGrowthBound
open AlgebraicGeometry Module Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 5000000
theorem volume_envelope_model {J : Type} [Fintype J]
    (Q : ℕ) (hQ : 0 < Q)
    (r : ℕ) (q : J → Polynomial ℝ) (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (q i).coeff r = intersection i)
    {S : ℕ → J → Type} [∀ n i, Fintype (S n i)]
    (marked : ∀ n i, S n i → Prop) [∀ n i, DecidablePred (marked n i)]
    (d : ℕ → ℕ)
    {A B : ℕ → ℕ → Type} [∀ n k, AddCommGroup (A n k)] [∀ n k, Module ℂ (A n k)]
    [∀ n k, FiniteDimensional ℂ (A n k)]
    [∀ n k, AddCommGroup (B n k)] [∀ n k, Module ℂ (B n k)]
    (res : ∀ n k, A n k →ₗ[ℂ] B n k)
    (bd : ∀ i, (q i).natDegree ≤ r)
    (ray : ℕ → ℕ → J → ℕ)
    (cost : ∀ n k, finrank ℂ (LinearMap.range (res n k)) ≤
      ∑ i, (Q*k) * ray n k i)
    (localBound : ∀ n i, ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (ray n k i : ℝ) ≤
        ((Finset.univ.filter (marked n i)).card : ℝ) * (q i).eval ((Q*k : ℕ) : ℝ) + E.eval ((Q*k : ℕ) : ℝ))
    (Z : ℕ → Scheme.{0}) [∀ n, AlgebraicGeometry.IsIntegral (Z n)]
    [∀ n, Algebra ℂ (Z n).functionField]
    (generic : ∀ n k, A n k →ₗ[ℂ] (Z n).functionField)
    (faithful : ∀ n k, Function.Injective (generic n k))
    {c : ℝ} (hc : 0 < c)
    {G : ℕ → Type} [∀ k, AddCommGroup (G k)] [∀ k, Module ℂ (G k)]
    {R : ℕ → ℕ → Type} [∀ n k, AddCommGroup (R n k)] [∀ n k, Module ℂ (R n k)]
    [∀ k, FiniteDimensional ℂ (G k)] [∀ n k, FiniteDimensional ℂ (R n k)]
    {K : Type} [Field K] [Algebra ℂ K] [∀ n, Module K (Z n).functionField] [∀ n, IsScalarTower ℂ K (Z n).functionField]
    (coeff : ∀ k, G (Q*k) →ₗ[ℂ] K) (hcoeff : ∀ k, Function.Injective (coeff k))

    (basis : ∀ n, Fin (d n) → (Z n).functionField)
    (indep : ∀ n, LinearIndependent K (basis n))
    (cut : ∀ n k, G (Q*k) →ₗ[ℂ] R n k)
    (products : ∀ n, ∀ᶠ k in atTop, ∀ i (a : LinearMap.ker (cut n k)),
      ∃ v, generic n k v = coeff k a.val • basis n i)
    (cutPoly : ℕ → Polynomial ℝ) (cutDegree : ∀ n, (cutPoly n).natDegree ≤ r)
    (cutUpper : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (R n k) : ℝ) ≤
      (cutPoly n).eval ((Q*k : ℕ) : ℝ))
    (upperSpace : ℕ → Type) [∀ k, AddCommGroup (upperSpace k)]
    [∀ k, Module ℂ (upperSpace k)] [∀ k, FiniteDimensional ℂ (upperSpace k)]
    (embed : ∀ᶠ k in atTop, ∃ f : G (Q*k) →ₗ[ℂ] upperSpace k, Function.Injective f)
    (poly : Polynomial ℝ) (polyDegree : poly.natDegree ≤ r + 1)
    (hilbert : ∀ᶠ k in atTop, (finrank ℂ (upperSpace k) : ℝ) = poly.eval ((Q*k : ℕ) : ℝ))
    (big : ∀ N : ℕ, ∃ k ≥ N, c ≤ ((r+1).factorial : ℝ) / ((Q*k : ℕ) : ℝ)^(r+1) *
      finrank ℂ (G (Q*k)))
    {D : Type} (Y : ℕ → ∀ j, Resolution D j)
    [∀ n k, FiniteDimensional ℂ (Y n (Q*k)).regular]
    (dim : ∀ n k, finrank ℂ (LinearMap.ker (res n k)) ≤ finrank ℂ (Y n (Q*k)).regular)
    (ample : ℕ → ℕ → Type) [∀ n j, AddCommGroup (ample n j)]
    [∀ n j, Module ℂ (ample n j)] [∀ n j, FiniteDimensional ℂ (ample n j)]
    (modelEmbed : ∀ n, ∀ᶠ j in atTop, ∃ f : (Y n j).regular →ₗ[ℂ] ample n j,
      Function.Injective f)
    (modelPoly : ℕ → Polynomial ℝ) (modelDegree : ∀ n, (modelPoly n).natDegree ≤ r+1)
    (modelHilbert : ∀ n, ∀ᶠ j in atTop,
      (finrank ℂ (ample n j) : ℝ) = (modelPoly n).eval (j : ℝ)) :
    0 < volumeMultiplePeak r Q (fun j => finrank ℂ (G j)) ∧
    ∀ n, (d n : ℝ) * volumeMultiplePeak r Q (fun j => finrank ℂ (G j)) - ((r+1 : ℕ) : ℝ) *
      (∑ i, intersection i * ((Finset.univ.filter (marked n i)).card : ℝ)) ≤
        sInf {x : ℝ | ∀ᶠ j : ℕ in atTop, ((r+1).factorial : ℝ) / (j : ℝ)^(r+1) *
        finrank ℂ (Y n j).regular ≤ x} := by
  classical
  refine ⟨(volume_exact_multiple_limit r Q hQ G upperSpace embed poly polyDegree hilbert hc big).1, ?_⟩
  refine volume_envelope_all_multiples Q hQ r q intersection lead marked d res bd ray cost localBound
    Z generic faithful hc (G := G) (R := R) (K := K) coeff hcoeff basis indep cut products
    cutPoly cutDegree cutUpper upperSpace embed poly polyDegree hilbert big
    (fun n j => ((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular) ?_ ?_
  · intro n k
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (dim n k)) (by positivity)
  · intro n
    exact tower_hilbert_bound (m := fun j => j) (r := r) tendsto_id
      (fun j => ↥(Y n j).regular) (ample n) (modelEmbed n) (modelPoly n)
      (modelDegree n) (modelHilbert n)
#print axioms volume_envelope_model
end Q473Plus.Cad
