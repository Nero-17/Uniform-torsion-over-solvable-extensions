import Q473VolumeNormalLoss
open MeasureTheory
open AlgebraicGeometry Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000

open scoped Classical
open Fin.CommRing in
theorem volume_separating_quotient_factorial_loss {J : Type} [Fintype J]
    {G : Type} [Group G] (N : ℕ → Subgroup G) [∀ n, (N n).Normal]
    [∀ n, Fintype (G ⧸ N n)]
    {P : Type} [Group P] (ρ : J → P) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, J → Equiv.Perm ((G ⧸ N n)))
    {Ω : Type} [MulAction G Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (inv : ∀ (g : G) (A : Set Ω), MeasurableSet A →
      μ ((fun x : Ω => g • x) ⁻¹' A) = μ A)
    (proj : ∀ n, Ω → (G ⧸ N n))
    (eqv : ∀ n (g : G) x, proj n (g • x) = g • proj n x)
    (meas : ∀ n d, MeasurableSet {x | proj n x = d})
    (refines : ∀ n m, n ≤ m → ∀ x y, proj m x = proj m y → proj n x = proj n y)
    (separates : ∀ x y, (∀ n, proj n x = proj n y) → x = y)
    (γ : J → G)
    (action : ∀ n i (d : (G ⧸ N n)), σ n i d = γ i • d)
    (mon : G →* P) (ray : ∀ i, mon (γ i) = ρ i)
    {F : ℕ → Type} [∀ n, Group (F n)] [∀ n, Finite (F n)]
    (test : ∀ n, P →* F n)
    (detect : Function.Injective (fun p : P => fun n => test n p))
    (factor : ∀ n, N n ≤ ((test n).comp mon).ker)
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i x, NeZero (e n i x)]
    (E : ∀ n i, (Σ x, Fin (e n i x) × Fin (deg n i x)) ≃ (G ⧸ N n))
    (step : ∀ n i x j k, σ n i (E n i ⟨x,j,k⟩) = E n i ⟨x,j+1,k⟩)
    (r : ℕ) (boundary : J → Polynomial ℝ) (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (boundary i).coeff r = intersection i)
    (rank : ℕ → J → ℕ) (error : ℕ → J → Polynomial ℝ)
    (small : ∀ n i, (error n i).degree < (r : WithBot ℕ))
    (genericLength : ∀ n i, rank n i =
      ∑ y ∈ discMarked (ρ i) (eps i) (e n i), e n i y * deg n i y)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    let p := fun n i => Polynomial.C (rank n i : ℝ) * boundary i + error n i
    (∀ n, (∑ i, ((r+1).factorial : ℝ) * (p n i).coeff r) =
      (r + 1 : ℝ) * ∑ i, intersection i * rank n i) ∧
    Tendsto (fun n => (∑ i, ((r+1).factorial : ℝ) * (p n i).coeff r) / Fintype.card ((G ⧸ N n)))
      atTop (𝓝 0) ∧
    Tendsto (fun j => (∑ i, ((r+1).factorial : ℝ) * (p (φ j) i).coeff r) /
      Fintype.card ((G ⧸ N (φ j)))) atTop (𝓝 0) := by

  have kernel (g : G) (hg : ∀ n, g ∈ N n) : mon g = 1 := by
    apply detect
    funext n
    change test n (mon g) = test n 1
    rw [map_one]
    exact factor n (hg n)
  exact volume_normal_quotient_factorial_loss N ρ eps pos σ μ inv proj eqv meas
    refines separates γ action mon ray kernel e deg E step r boundary intersection
    lead rank error small genericLength φ hφ

end Q473Plus.Cad
