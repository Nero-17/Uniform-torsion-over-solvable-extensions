import TowerHilbertRestriction
import TowerExactHilbert
import TowerRestrictionRealization
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

set_option synthInstance.maxHeartbeats 450000
set_option maxHeartbeats 2400000

theorem geometric_hilbert_exact {Ω G : Type} [Field Ω] [Algebra ℂ Ω] [Group G]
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
    (data : ∀ n k, Nonempty (RestrictionRealization (D n k) (U n k)))
    (V W : ℕ → ℕ → Type)
    [∀ n k, AddCommGroup (V n k)] [∀ n k, Module ℂ (V n k)] [∀ n k, FiniteDimensional ℂ (V n k)]
    [∀ n k, AddCommGroup (W n k)] [∀ n k, Module ℂ (W n k)] [∀ n k, FiniteDimensional ℂ (W n k)]
    (seq : ∀ n, ∀ᶠ k in atTop, ∃ i : V n k →ₗ[ℂ] W n k, ∃ p : W n k →ₗ[ℂ] U n k,
      Function.Injective i ∧ Function.Surjective p ∧ LinearMap.range i = LinearMap.ker p)
    (p t q : ℕ → Polynomial ℝ)
    (dp : ∀ n, (p n).natDegree ≤ r+1) (dt : ∀ n, (t n).natDegree ≤ r+1)
    (dq : ∀ n, (q n).natDegree ≤ r+1)
    (same : ∀ n, (p n).coeff (r+1) = (t n).coeff (r+1))
    (hw : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (W n k) : ℝ) = (p n).eval (m k : ℝ))
    (hv : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (V n k) : ℝ) = (t n).eval (m k : ℝ))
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
  have h n := tower_restriction_polynomial m (V n) (W n) (U n) (seq n)
    (p n) (t n) r (dp n) (dt n) (same n) (hw n) (hv n)
  exact geometric_hilbert_restriction σ H N base precompose star contra stable y generate positive
    hm X D U data (fun n => p n - t n) q (fun n => (h n).1) dq (fun n => (h n).2)
    ample hilbert J ord A E mulord member hsection regular
end Q473Plus.Cad
