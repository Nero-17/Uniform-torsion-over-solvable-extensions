import Q473VolumeConstructedBoundary
import Q473VolumeNestedNull
open MeasureTheory
open AlgebraicGeometry Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000

open scoped Classical
open Fin.CommRing in
theorem volume_nested_boundary_peak {ι J : Type} [Fintype J]
    {G : Type} [Group G] (L : ℕ → Subgroup G) (anti : Antitone L)
    [∀ n, Fintype (G ⧸ L n)] [MeasurableSpace (G ⧸ (⨅ n, L n))]
    [MeasurableSpace G] (ν : Measure G)
    (μ : Measure (G ⧸ (⨅ n, L n))) [IsProbabilityMeasure μ]
    (push : ∀ s : Set (G ⧸ (⨅ n, L n)), MeasurableSet s →
      μ s = ν ((fun a : G => (↑a : G ⧸ (⨅ n, L n))) ⁻¹' s))
    (inv : ∀ (g : G) (s : Set (G ⧸ (⨅ n, L n))), MeasurableSet s →
      μ ((fun x : G ⧸ (⨅ n, L n) => g • x) ⁻¹' s) = μ s)
    (meas : ∀ n d, MeasurableSet {x | volumeCosetMap (iInf_le L n) x = d})
    {P : Type} [Group P] (ρ : J → P) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    (γ : J → G)
    (fixedMeas : ∀ i (k : ℕ), MeasurableSet {x : G ⧸ (⨅ n, L n) | (γ i ^ k) • x = x})
    (conjZero : ∀ i (k : ℕ), ρ i ^ k ≠ 1 →
      ν {a : G | a⁻¹ * (γ i ^ k) * a ∈ (⨅ n, L n)} = 0)
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i x, NeZero (e n i x)]
    (E : ∀ n i, (Σ x, Fin (e n i x) × Fin (deg n i x)) ≃ (G ⧸ L n))
    (step : ∀ n i x j k, (MulAction.toPermHom G (G ⧸ L n) (γ i)) (E n i ⟨x,j,k⟩) = E n i ⟨x,j+1,k⟩)
    {r : ℕ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {X : ℕ → ∀ k, Resolution ι (m k)}
    {W : ℕ → Type} [∀ n, Field (W n)] [∀ n, Algebra ℂ (W n)]
    {v : ℕ → ℝ} (charts : ∀ n, RegularSectionCharts r m (X n) (W n) (v n))
    (upper : ∀ n, ∀ t : ℝ, v n < t → ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t)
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
    (extension : ∀ n k, ↥(markedCoefficientSpace (Z n) (U n) (hZ n) (w n k) (m k) (x n))
      →ₗ[ℂ] (X n k).regular)
    (he : ∀ n k, Function.Injective (extension n k))
    (hx : ∀ n i j, x n i j ≠ 0)
    [∀ n i j, IsNoetherianRing (Fibre (x n i) j)]
    (B : ∀ n k i, BoundaryAtlas (chart n k) (x n i) (m k))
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
    (b : ∀ n, (G ⧸ L n) → (Z n).functionField) (ind : ∀ n, LinearIndependent K (b n))
    (base : ∀ k, H k →ₗ[ℂ] K) (inj : ∀ k, Function.Injective (base k))
    (t : ∀ n k, H k →ₗ[ℂ] R n k) 
    (lift : ∀ n k, (G ⧸ L n) → (LinearMap.ker (t n k)) →ₗ[ℂ] A n k)
    (clear : ∀ n k i u, generic n k (lift n k i u) = base k u.val • b n i)
    (emb : ∀ n, ∀ᶠ k in atTop, ∃ f : R n k →ₗ[ℂ] S n k, Function.Injective f)
    (q : ℕ → Polynomial ℝ) (qdeg : ∀ n, (q n).natDegree ≤ r)
    (hilb : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (S n k) : ℝ) = (q n).eval (m k : ℝ))
    (T : ℕ → Type) [∀ k, AddCommGroup (T k)] [∀ k, Module ℂ (T k)]
    [∀ k, FiniteDimensional ℂ (T k)]
    (embed : ∀ᶠ k in atTop, ∃ f : H k →ₗ[ℂ] T k, Function.Injective f)
    (hp : Polynomial ℝ) (hd : hp.natDegree ≤ r + 1)
    (ht : ∀ᶠ k in atTop, (finrank ℂ (T k) : ℝ) = hp.eval (m k : ℝ))
    (positive : 0 < sInf {z : ℝ | ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (H k) ≤ z})
    (boundary : J → Polynomial ℝ)
    (bd : ∀ i, (boundary i).natDegree ≤ r)
    (rank : ℕ → J → ℕ)
    (genericLength : ∀ n i, rank n i =
      ∑ y ∈ discMarked (ρ i) (eps i) (e n i), e n i y * deg n i y)
    (error : ℕ → J → Polynomial ℝ)
    (small : ∀ n i, (error n i).degree < (r : WithBot ℕ))
    (compare : ∀ n i, ∀ᶠ k in atTop,
      (finrank ℂ (B n k i).sections : ℝ) =
        (rank n i : ℝ) * (boundary i).eval (m k : ℝ) + (error n i).eval (m k : ℝ)) :
    0 < liminf (fun n => ENNReal.ofReal
      (sInf {t : ℝ | ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t} /
        (Fintype.card ((G ⧸ L n)) : ℝ))) atTop := by
  refine volume_constructed_boundary_peak (D := fun n => G ⧸ L n) (C := C)
    ρ eps pos (fun n i => MulAction.toPermHom G (G ⧸ L n) (γ i)) ?_
    e deg E step hm charts upper Z U hZ w x chart generic matching hg extension he hx B
    b ind base inj t lift clear emb q qdeg hilb T embed hp hd ht positive boundary bd
    rank genericLength error small compare
  intro i k hk
  have hz : μ {z : G ⧸ (⨅ n, L n) | (γ i ^ k) • z = z} = 0 := by
    rw [push _ (fixedMeas i k), volume_coset_fixed_preimage]
    exact conjZero i k hk
  refine (volume_nested_null L anti μ inv meas (γ i) k hz).congr' ?_
  filter_upwards with n
  apply congrArg (fun a : ℕ => (a : ℝ) / Fintype.card (G ⧸ L n))
  apply congrArg Finset.card
  ext d
  simp only [fixedSheets, Finset.mem_filter, Finset.mem_univ, true_and, ← map_pow]
  <;> rfl

#print axioms volume_nested_boundary_peak
end Q473Plus.Cad
