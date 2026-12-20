import Q473VolumeTransitiveLoss
open MeasureTheory
open AlgebraicGeometry Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000

open scoped Classical
open Fin.CommRing in
theorem volume_normal_quotient_factorial_loss {J : Type} [Fintype J]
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
    (kernel : ∀ g : G, (∀ n, g ∈ N n) → mon g = 1)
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

  refine volume_transitive_factorial_loss (D := fun n => G ⧸ N n)
    ρ eps pos σ μ inv proj eqv meas refines separates γ action ?_
    e deg E step r boundary intersection lead rank error small genericLength φ hφ
  intro i k hk _
  have empty : {x : Ω | (γ i ^ k) • x = x} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    apply hk
    rw [← ray i, ← map_pow]
    apply kernel
    intro n
    have fixed : (γ i ^ k) • proj n x = proj n x :=
      (eqv n (γ i ^ k) x).symm.trans (congrArg (proj n) (show (γ i ^ k) • x = x from hx))
    have cancel : (QuotientGroup.mk' (N n)) (γ i ^ k) * proj n x = 1 * proj n x := by
      rw [one_mul]
      generalize proj n x = y at fixed ⊢
      induction y using QuotientGroup.induction_on with
      | _ y => exact fixed
    exact (QuotientGroup.eq_one_iff _).mp (mul_right_cancel cancel)
  rw [empty, measure_empty]

end Q473Plus.Cad
