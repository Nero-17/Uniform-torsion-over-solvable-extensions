import TowerResidueEmbed
import TowerGeometricFields
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

set_option synthInstance.maxHeartbeats 450000
set_option maxHeartbeats 2400000

theorem geometric_restriction_upper {Ω G : Type} [Field Ω] [Algebra ℂ Ω] [Group G]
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
    (restr : ∀ n k, (X n k).regular →ₗ[ℂ] U n k)
    (divisible : ∀ n, ∀ᶠ k in atTop, ∀ z, restr n k z = 0 →
      ∀ i j, (D n k).h i j ∣ (D n k).a i j z)
    (p q : ℕ → Polynomial ℝ)
    (dp : ∀ n, (p n).natDegree ≤ r) (dq : ∀ n, (q n).natDegree ≤ r+1)
    (hu : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (U n k) : ℝ) = (p n).eval (m k : ℝ))
    (hv : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (X n k).regular : ℝ) ≤ (q n).eval (m k : ℝ)) :
    ∃ volume : ℕ → ℝ,
      (∀ n, ∀ t : ℝ, volume n < t → ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t) ∧
      ∀ n, (star n (base n)).fieldRange.FG ∧
        (star n (base n)).fieldRange ≠ ⊥ ∧
        RegularSectionCharts r m (X n) (star n (base n)).fieldRange (volume n) ∧
        ∀ g ∈ H ⊔ N n, ∀ z ∈ (star n (base n)).fieldRange, σ g z = z := by
  have embedU (n : ℕ) : ∀ᶠ k in atTop,
      ∃ f : LinearMap.range (D n k).residues →ₗ[ℂ] U n k, Function.Injective f := by
    filter_upwards [divisible n] with k hk
    exact (D n k).residue_embedding (restr n k) hk
  obtain ⟨pull, baseEq, equiv⟩ := geometric_sheet_embeddings σ H N base precompose star contra stable
  have fieldData := period_field_targets σ H N pull equiv y generate positive
  simp only [baseEq] at fieldData
  have aux (n : ℕ) : ∃ v : ℝ, (∀ t : ℝ, v < t → ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t) ∧
      RegularSectionCharts r m (X n) (star n (base n)).fieldRange v := by
    obtain ⟨C, cost⟩ := tower_hilbert_cost hm
      (fun k => ↥(LinearMap.range (D n k).residues)) (U n) (embedU n) (p n) (dp n) (hu n)
    refine regular_volume_from_bound (X := X n)
      (B := fun k => ↥(LinearMap.range (D n k).residues))
      (fun k => (D n k).res) (fun k => (D n k).charts) C cost ?_
    let L := ∑ i ∈ Finset.range (r + 1 + 1), |(q n).coeff i|
    refine ⟨((r+1).factorial : ℝ) * L, ?_⟩
    filter_upwards [hv n, hm.eventually (eventually_ge_atTop 1)] with k hk hmk
    have grow : (q n).eval (m k : ℝ) ≤ L * (m k : ℝ)^(r+1) := by
      unfold L
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (dq n)), Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (by exact_mod_cast hmk) hi')
        (by positivity) (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left (hk.trans grow) (show 0 ≤ ((r+1).factorial : ℝ) /
      (m k : ℝ)^(r+1) by positivity)).trans ?_
    have hn : (m k : ℝ) ≠ 0 := by positivity
    exact le_of_eq (by field_simp)
  choose volume upper chart using aux
  exact ⟨volume, upper, fun n =>
    ⟨(fieldData n).1, (fieldData n).2.1, chart n, (fieldData n).2.2⟩⟩

end Q473Plus.Cad

