import TowerBounded

open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

theorem coordinate_models {Ω G : Type} [Field Ω] [Algebra ℂ Ω] [Group G]
    (σ : G →* (Ω ≃ₐ[ℂ] Ω)) (H : Subgroup G) (N : ℕ → Subgroup G)
    {I : ℕ → Type} [∀ n, Fintype (I n)] (x : ∀ n, I n → Ω)
    (vary : ∀ n, ∃ i, x n i ∉ (⊥ : IntermediateField ℂ Ω))
    (fixed : ∀ n, ∀ g ∈ H ⊔ N n, ∀ i, σ g (x n i) = x n i)
    {ι : Type} {r : ℕ} {m : ℕ → ℕ} (X : ℕ → ∀ k, Resolution ι (m k))
    {B : ℕ → ℕ → Type} [∀ n k, AddCommGroup (B n k)] [∀ n k, Module ℂ (B n k)]
    [∀ n k, FiniteDimensional ℂ (B n k)]
    (res : ∀ n k, (X n k).regular →ₗ[ℂ] B n k)
    (localData : ∀ n k, RestrictionCharts ℂ
      (IntermediateField.adjoin ℂ (Set.range (x n))) (res n k))
    (C : ℕ → ℝ) (cost : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (B n k) : ℝ) ≤ C n * (m k : ℝ)^r)
    (bound : ∀ n, ∃ M : ℝ, ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ M) :
    ∃ volume : ℕ → ℝ,
      (∀ n, ∀ t : ℝ, volume n < t → ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t) ∧
      ∀ᶠ n in atTop, ∃ W : IntermediateField ℂ Ω, W.FG ∧ W ≠ ⊥ ∧
        RegularSectionCharts r m (X n) W (volume n) ∧
        (∀ g ∈ H, ∀ z ∈ W, σ g z = z) ∧ (∀ g ∈ N n, ∀ z ∈ W, σ g z = z) := by
  choose vol hu hcharts using fun n => regular_volume_from_bound
    (X := X n) (W := IntermediateField.adjoin ℂ (Set.range (x n)))
    (r := r) (res n) (localData n) (C n) (cost n) (bound n)
  refine ⟨vol, hu, Eventually.of_forall fun n => ?_⟩
  exact coordinate_target σ H (N n) (x n) (vary n) (fixed n) (hcharts n)

end Q473Plus.Cad
