import Q473VolumeFibreProb
import Q473VolumeNull

open Filter Topology MeasureTheory
namespace Q473Plus.Cad

open scoped Classical in
theorem volume_invariant_null_of_power
    {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (inv : ∀ (g : G) (A : Set X), MeasurableSet A →
      μ ((fun x : X => g • x) ⁻¹' A) = μ A)
    {D : ℕ → Type*} [∀ n, MulAction G (D n)]
    [∀ n, MulAction.IsPretransitive G (D n)]
    [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (p : ∀ n, X → D n)
    (eqv : ∀ n (g : G) x, p n (g • x) = g • p n x)
    (meas : ∀ n d, MeasurableSet {x | p n x = d})
    (refines : ∀ n m, n ≤ m → ∀ x y, p m x = p m y → p n x = p n y)
    (separates : ∀ x y, (∀ n, p n x = p n y) → x = y)
    (γ : G) (k : ℕ) (null : μ {x : X | (γ ^ k) • x = x} = 0) :
    Tendsto (fun n =>
      ((Finset.univ.filter fun d : D n => (γ ^ k) • d = d).card : ℝ) /
        Fintype.card (D n)) atTop (𝓝 0) := by
  have fibres := fun (n : ℕ) =>
    volume_finite_projection_uniform (G := G) μ inv (p n) (eqv n) (meas n)
  exact volume_null_of_separating_projections μ p refines separates
    (fun n s => (fibres n s).1) (fun n s => (fibres n s).2)
    (fun x => (γ ^ k) • x) (fun _ d => (γ ^ k) • d)
    (fun n => eqv n (γ ^ k)) null

end Q473Plus.Cad
