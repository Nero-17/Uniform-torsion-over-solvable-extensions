import Q473VolumeFactorialLoss
import Q473VolumeFixedNull
open MeasureTheory
open AlgebraicGeometry Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000

open scoped Classical
open Fin.CommRing in
theorem volume_transitive_factorial_loss {J : Type} [Fintype J]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {P : Type} [Group P] (ρ : J → P) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, J → Equiv.Perm (D n))
    {G Ω : Type} [Group G] [MulAction G Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (inv : ∀ (g : G) (A : Set Ω), MeasurableSet A →
      μ ((fun x : Ω => g • x) ⁻¹' A) = μ A)
    [∀ n, MulAction G (D n)]
    [∀ n, MulAction.IsPretransitive G (D n)]
    (proj : ∀ n, Ω → D n)
    (eqv : ∀ n (g : G) x, proj n (g • x) = g • proj n x)
    (meas : ∀ n d, MeasurableSet {x | proj n x = d})
    (refines : ∀ n m, n ≤ m → ∀ x y, proj m x = proj m y → proj n x = proj n y)
    (separates : ∀ x y, (∀ n, proj n x = proj n y) → x = y)
    (γ : J → G)
    (action : ∀ n i (d : D n), σ n i d = γ i • d)
    (null : ∀ i (k : ℕ), ρ i ^ k ≠ 1 → MeasurableSet {x : Ω | (γ i ^ k) • x = x} → μ {x : Ω | (γ i ^ k) • x = x} = 0)
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i x, NeZero (e n i x)]
    (E : ∀ n i, (Σ x, Fin (e n i x) × Fin (deg n i x)) ≃ D n)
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
    Tendsto (fun n => (∑ i, ((r+1).factorial : ℝ) * (p n i).coeff r) / Fintype.card (D n))
      atTop (𝓝 0) ∧
    Tendsto (fun j => (∑ i, ((r+1).factorial : ℝ) * (p (φ j) i).coeff r) /
      Fintype.card (D (φ j))) atTop (𝓝 0) := by
  have same (n : ℕ) (i : J) (k : ℕ) : fixedSheets (σ n i) k =
      fixedSheets (MulAction.toPermHom G (D n) (γ i)) k := by
    have h : σ n i = MulAction.toPermHom G (D n) (γ i) := by
      ext d
      exact action n i d
    rw [h]
  have fixedMeas (g : G) : MeasurableSet {x : Ω | g • x = x} := by
    let F (n : ℕ) := Finset.univ.filter (fun d : D n => g • d = d)
    have h : {x : Ω | g • x = x} = ⋂ n, {x | proj n x ∈ F n} := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_iInter, F, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hy n
        rw [← eqv, hy]
      · intro hy
        exact separates _ _ (fun n => (eqv n g y).trans (hy n))
    rw [h]
    exact MeasurableSet.iInter fun n =>
      (volume_finite_projection_uniform μ inv (proj n) (eqv n) (meas n) (F n)).1
  have hnull := volume_fixedSheets_invariant_null μ inv proj eqv meas refines separates
    ρ γ σ same (fun i k hk => null i k hk (fixedMeas (γ i ^ k)))

  have mass (i : J) : Tendsto (fun n => (rank n i : ℝ) / Fintype.card (D n))
      atTop (𝓝 0) := by
    have h := arbitrary_disc_mass (C := fun n => C n i) (fun n => σ n i)
      (ρ i) (hnull i) (pos i) (fun n => e n i) (fun n => deg n i)
      (fun n => E n i) (fun n => step n i)
    refine h.congr' (Eventually.of_forall fun n => ?_)
    exact congrArg (fun a : ℕ => (a : ℝ) / Fintype.card (D n)) (genericLength n i).symm
  have loss := volume_boundary_factorial_loss r boundary intersection lead rank error
    small (fun n => Fintype.card (D n)) mass
  exact ⟨loss.1, loss.2, loss.2.comp hφ⟩

end Q473Plus.Cad

