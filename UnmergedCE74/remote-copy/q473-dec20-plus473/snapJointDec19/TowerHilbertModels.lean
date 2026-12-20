import TowerChartMap
import TowerPullbackFixed
import TowerGrowthBound

open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

set_option synthInstance.maxHeartbeats 450000
set_option maxHeartbeats 2400000

theorem pullback_hilbert_models {Ω G : Type} [Field Ω] [Algebra ℂ Ω] [Group G]
    (σ : G →* (Ω ≃ₐ[ℂ] Ω)) (H : Subgroup G) (N : ℕ → Subgroup G)
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, Algebra ℂ (K n)]
    (pull : ∀ n, K n →ₐ[ℂ] Ω)
    (onH : ∀ n, ∀ g ∈ H, ∀ z, σ g (pull n z) = pull n z)
    (onN : ∀ n, ∀ g ∈ N n, ∀ z, σ g (pull n z) = pull n z)
    {I : ℕ → Type} [∀ n, Fintype (I n)] (y : ∀ n, I n → K n)
    (nonconstant : ∀ n, ∃ i, y n i ∉ (⊥ : IntermediateField ℂ (K n)))
    {ι : Type} {r : ℕ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (X : ℕ → ∀ k, Resolution ι (m k))
    (D : ∀ n k, LocalCoefficients ℂ
      (IntermediateField.adjoin ℂ (Set.range fun i => pull n (y n i))) (X n k).regular)
    (U V : ℕ → ℕ → Type)
    [∀ n k, AddCommGroup (U n k)] [∀ n k, Module ℂ (U n k)]
    [∀ n k, FiniteDimensional ℂ (U n k)]
    [∀ n k, AddCommGroup (V n k)] [∀ n k, Module ℂ (V n k)]
    [∀ n k, FiniteDimensional ℂ (V n k)]
    (embedU : ∀ n, ∀ᶠ k in atTop, ∃ f : LinearMap.range (D n k).residues →ₗ[ℂ] U n k,
      Function.Injective f)
    (embedV : ∀ n, ∀ᶠ k in atTop, ∃ f : (X n k).regular →ₗ[ℂ] V n k, Function.Injective f)
    (p q : ℕ → Polynomial ℝ)
    (dp : ∀ n, (p n).natDegree ≤ r) (dq : ∀ n, (q n).natDegree ≤ r+1)
    (hu : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (U n k) : ℝ) = (p n).eval (m k : ℝ))
    (hv : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (V n k) : ℝ) = (q n).eval (m k : ℝ)) :
    ∃ volume : ℕ → ℝ,
      (∀ n, ∀ t : ℝ, volume n < t → ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t) ∧
      ∀ᶠ n in atTop, ∃ W : IntermediateField ℂ Ω, W.FG ∧ W ≠ ⊥ ∧
        RegularSectionCharts r m (X n) W (volume n) ∧
        (∀ g ∈ H, ∀ z ∈ W, σ g z = z) ∧ (∀ g ∈ N n, ∀ z ∈ W, σ g z = z) := by
  obtain ⟨vary, fixed⟩ := pullback_coordinate_inputs σ H N pull onH onN y nonconstant
  choose C cost using fun n => tower_hilbert_cost hm
    (fun k => ↥(LinearMap.range (D n k).residues)) (U n) (embedU n) (p n) (dp n) (hu n)
  refine coordinate_models σ H N (fun n i => pull n (y n i)) vary fixed X
    (B := fun n k => ↥(LinearMap.range (D n k).residues))
    (fun n k => (D n k).res) (fun n k => (D n k).charts) C cost ?_
  intro n
  exact tower_hilbert_bound hm (fun k => ↥(X n k).regular) (V n) (embedV n)
    (q n) (dq n) (hv n)

end Q473Plus.Cad
