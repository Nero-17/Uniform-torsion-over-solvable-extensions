import Q473VolumeInvariantNull
import TowerVol24FixedCover

open Q473Plus.Volume Filter Topology MeasureTheory
namespace Q473Plus.Cad

open scoped Classical in
theorem volume_fixedSheets_invariant_null
    {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (inv : ∀ (g : G) (A : Set X), MeasurableSet A →
      μ ((fun x : X => g • x) ⁻¹' A) = μ A)
    {D : ℕ → Type} [∀ n, MulAction G (D n)]
    [∀ n, MulAction.IsPretransitive G (D n)]
    [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (p : ∀ n, X → D n)
    (eqv : ∀ n (g : G) x, p n (g • x) = g • p n x)
    (meas : ∀ n d, MeasurableSet {x | p n x = d})
    (refines : ∀ n m, n ≤ m → ∀ x y, p m x = p m y → p n x = p n y)
    (separates : ∀ x y, (∀ n, p n x = p n y) → x = y)
    {J P : Type} [Group P] (ρ : J → P) (γ : J → G)
    (σ : ∀ n, J → Equiv.Perm (D n))
    (same : ∀ n i k, fixedSheets (σ n i) k =
      fixedSheets (MulAction.toPermHom G (D n) (γ i)) k)
    (null : ∀ i (k : ℕ), ρ i ^ k ≠ 1 → μ {x : X | (γ i ^ k) • x = x} = 0) :
    ∀ i (k : ℕ), ρ i ^ k ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0) := by
  intro i k hk
  refine (volume_invariant_null_of_power μ inv p eqv meas refines separates
    (γ i) k (null i k hk)).congr ?_
  intro n
  have sheets : fixedSheets (σ n i) k =
      Finset.univ.filter (fun d : D n => (γ i ^ k) • d = d) := by
    rw [same n i k]
    ext d
    simp only [fixedSheets, Finset.mem_filter, Finset.mem_univ, true_and, ← map_pow]
    <;> rfl
  rw [sheets]

end Q473Plus.Cad
