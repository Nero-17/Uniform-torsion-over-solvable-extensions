import TowerGlobalBound
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

set_option synthInstance.maxHeartbeats 450000
set_option maxHeartbeats 2400000

theorem geometric_regular_ample {Ω G : Type} [Field Ω] [Algebra ℂ Ω] [Group G]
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
    (clear : ∀ n, ∀ᶠ k in atTop, ∃ c : (star n (base n)).fieldRange, c ≠ 0 ∧
      ∀ z, c * (D n k).g z ∈ ample n k) :
    ∃ volume : ℕ → ℝ,
      (∀ n, ∀ t : ℝ, volume n < t → ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t) ∧
      ∀ n, (star n (base n)).fieldRange.FG ∧
        (star n (base n)).fieldRange ≠ ⊥ ∧
        RegularSectionCharts r m (X n) (star n (base n)).fieldRange (volume n) ∧
        ∀ g ∈ H ⊔ N n, ∀ z ∈ (star n (base n)).fieldRange, σ g z = z := by
  refine geometric_regular_upper σ H N base precompose star contra stable y generate positive
    hm X D U embedU p q dp dq hu ?_
  intro n
  filter_upwards [hilbert n, clear n] with k hk hc
  obtain ⟨c, hne, contains⟩ := hc
  let mult : (star n (base n)).fieldRange →ₗ[ℂ] (star n (base n)).fieldRange :=
    { toFun := fun a => c * a
      map_add' := fun a b => mul_add c a b
      map_smul' := fun t a => by
        change c * (t • a) = t • (c * a)
        exact mul_smul_comm t c a }
  let f := (mult.comp (D n k).g).codRestrict (ample n k) contains
  have inj : Function.Injective f := by
    intro z w he
    have eq : c * (D n k).g z = c * (D n k).g w := congrArg Subtype.val he
    exact (D n k).hg (mul_left_cancel₀ hne eq)
  rw [← hk]
  exact_mod_cast LinearMap.finrank_le_finrank_of_injective inj

end Q473Plus.Cad
