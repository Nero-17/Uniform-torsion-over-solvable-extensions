import TowerDivisorClear
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

set_option synthInstance.maxHeartbeats 450000
set_option maxHeartbeats 2400000

theorem geometric_regular_divisor {Ω G : Type} [Field Ω] [Algebra ℂ Ω] [Group G]
    (σ : G →* (Ω ≃ₐ[ℂ] Ω)) (H : Subgroup G) (N : ℕ → Subgroup G)
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, Algebra ℂ (K n)]
    {Maps : ℕ → Type} (base : ∀ n, Maps n)
    (precompose : ∀ n, Maps n → G → Maps n)
    (star : ∀ n, Maps n → (K n →ₐ[ℂ] Ω))
    (contra : ∀ n g z, star n (precompose n (base n) g⁻¹) z =
      σ g (star n (base n) z))
    (stable : ∀ n g, g ∈ H ⊔ N n → precompose n (base n) g = base n)
    {I : ℕ → Type} [∀ n, Fintype (I n)] (y : ∀ n, I n → K n)
    (generate : ∀ n, IntermediateField.adjoin ℂ (Set.range (y n)) = ⊤)
    (positive : ∀ n, ∃ x : K n, Transcendental ℂ x)
    {ι : Type} {r : ℕ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (X : ℕ → ∀ k, Resolution ι (m k))
    (D : ∀ n k, LocalCoefficients ℂ
      (star n (base n)).fieldRange (X n k).regular)
    (U : ℕ → ℕ → Type)
    [∀ n k, AddCommGroup (U n k)] [∀ n k, Module ℂ (U n k)]
    [∀ n k, FiniteDimensional ℂ (U n k)]
    (embedU : ∀ n, ∀ᶠ k in atTop, ∃ f : LinearMap.range (D n k).residues →ₗ[ℂ] U n k,
      Function.Injective f)
    (p q : ℕ → Polynomial ℝ)
    (dp : ∀ n, (p n).natDegree ≤ r) (dq : ∀ n, (q n).natDegree ≤ r+1)
    (hu : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (U n k) : ℝ) = (p n).eval (m k : ℝ))
    (ample : ∀ n k : ℕ, Submodule ℂ (star n (base n)).fieldRange)
    [∀ n k, FiniteDimensional ℂ (ample n k)]
    (hilbert : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (ample n k) : ℝ) = (q n).eval (m k : ℝ))
    (J : ℕ → Type)
    (ord : ∀ n, J n → (star n (base n)).fieldRange → ℤ)
    (A E : ∀ n, J n → ℤ)
    (mulord : ∀ n i x y, x ≠ 0 → y ≠ 0 →
      ord n i (x * y) = ord n i x + ord n i y)
    (member : ∀ n k x, x ∈ ample n k ↔
      x = 0 ∨ ∀ i, 0 ≤ ord n i x + (m k : ℤ) * A n i)
    (hsection : ∀ n, ∃ t, t ≠ 0 ∧ ∀ i, E n i ≤ ord n i t + A n i)
    (regular : ∀ n k z, (D n k).g z ≠ 0 → ∀ i,
      0 ≤ ord n i ((D n k).g z) + (m k : ℤ) * E n i) :
    ∃ volume : ℕ → ℝ,
      (∀ n, ∀ t : ℝ, volume n < t → ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t) ∧
      ∀ n, (star n (base n)).fieldRange.FG ∧
        (star n (base n)).fieldRange ≠ ⊥ ∧
        RegularSectionCharts r m (X n) (star n (base n)).fieldRange (volume n) ∧
        ∀ g ∈ H ⊔ N n, ∀ z ∈ (star n (base n)).fieldRange, σ g z = z := by
  refine geometric_regular_ample σ H N base precompose star contra stable y generate positive
    hm X D U embedU p q dp dq hu ample hilbert ?_
  intro n
  obtain ⟨t, ht, hshift⟩ := hsection n
  exact Eventually.of_forall fun k => tower_clear_divisors (D n k).g
    (ord n) (A n) (E n) (m k) (ample n k : Set _) (mulord n)
    (member n k) t ht hshift (regular n k)

end Q473Plus.Cad
