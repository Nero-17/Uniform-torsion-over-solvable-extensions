import TowerPeriodField
import TowerChartMap
import TowerPullbackFixed
import TowerGrowthBound

open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

set_option synthInstance.maxHeartbeats 450000
set_option maxHeartbeats 2400000

theorem period_hilbert_fields {Ω G : Type} [Field Ω] [Algebra ℂ Ω] [Group G]
    (σ : G →* (Ω ≃ₐ[ℂ] Ω)) (H : Subgroup G) (N : ℕ → Subgroup G)
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, Algebra ℂ (K n)]
    (pull : ∀ n, (G ⧸ (H ⊔ N n)) → (K n →ₐ[ℂ] Ω))
    (equiv : ∀ n (g : G) s z, σ g (pull n s z) = pull n (g • s) z)
    {I : ℕ → Type} [∀ n, Fintype (I n)] (y : ∀ n, I n → K n)
    (generate : ∀ n, IntermediateField.adjoin ℂ (Set.range (y n)) = ⊤)
    (positive : ∀ n, ∃ x : K n, Transcendental ℂ x)
    {ι : Type} {r : ℕ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (X : ℕ → ∀ k, Resolution ι (m k))
    (D : ∀ n k, LocalCoefficients ℂ
      (pull n (↑(1 : G))).fieldRange (X n k).regular)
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
      ∀ n, (pull n (↑(1 : G))).fieldRange.FG ∧
        (pull n (↑(1 : G))).fieldRange ≠ ⊥ ∧
        RegularSectionCharts r m (X n) (pull n (↑(1 : G))).fieldRange (volume n) ∧
        ∀ g ∈ H ⊔ N n, ∀ z ∈ (pull n (↑(1 : G))).fieldRange, σ g z = z := by
  have fieldData := period_field_targets σ H N pull equiv y generate positive
  have aux (n : ℕ) : ∃ v : ℝ, (∀ t : ℝ, v < t → ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t) ∧
      RegularSectionCharts r m (X n) (pull n (↑(1 : G))).fieldRange v := by
    obtain ⟨C, cost⟩ := tower_hilbert_cost hm
      (fun k => ↥(LinearMap.range (D n k).residues)) (U n) (embedU n) (p n) (dp n) (hu n)
    refine regular_volume_from_bound (X := X n)
      (B := fun k => ↥(LinearMap.range (D n k).residues))
      (fun k => (D n k).res) (fun k => (D n k).charts) C cost ?_
    exact tower_hilbert_bound hm (fun k => ↥(X n k).regular) (V n) (embedV n)
      (q n) (dq n) (hv n)
  choose volume upper chart using aux
  exact ⟨volume, upper, fun n =>
    ⟨(fieldData n).1, (fieldData n).2.1, chart n, (fieldData n).2.2⟩⟩

end Q473Plus.Cad
