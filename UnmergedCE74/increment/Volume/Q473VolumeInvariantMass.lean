import Q473VolumeFixedNull
import Q473VolumePowerMass

open Q473Plus.Volume Filter Topology MeasureTheory
namespace Q473Plus.Cad

open scoped Classical in
theorem volume_invariant_short_ray_mass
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
    {J P : Type} [Fintype J] [Group P] (w : J → ℝ) (hw : ∀ i, 0 < w i) (ρ : J → P) (γ : J → G)
    (σ : ∀ n, J → Equiv.Perm (D n))
    (same : ∀ n i k, fixedSheets (σ n i) k =
      fixedSheets (MulAction.toPermHom G (D n) (γ i)) k)
    (null : ∀ i (k : ℕ), ρ i ^ k ≠ 1 → μ {x : X | (γ i ^ k) • x = x} = 0) :
    ∃ powers : J → Finset ℕ,
      (∀ i k, k ∈ powers i → 0 < k ∧ ρ i ^ k ≠ 1) ∧
      (∀ i (e : ℕ), 0 < e →
        (if orderOf (ρ i) = 0 then w i * e < 1 else e < orderOf (ρ i)) →
        ∀ n (x : D n), (σ n i ^ e) x = x → ∃ k ∈ powers i, (σ n i ^ k) x = x) ∧
      Tendsto (fun n => ∑ i, ∑ k ∈ powers i,
        ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0) := by
  exact volume_short_ray_power_mass ρ w hw σ
    (volume_fixedSheets_invariant_null μ inv p eqv meas refines separates ρ γ σ same null)

end Q473Plus.Cad
