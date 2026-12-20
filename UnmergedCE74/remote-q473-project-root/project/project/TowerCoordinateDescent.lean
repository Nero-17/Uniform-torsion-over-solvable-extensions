import TowerPeriodHilbert

open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

set_option synthInstance.maxHeartbeats 450000
set_option maxHeartbeats 2400000

theorem tower_pullback_ext {K Ω I : Type} [Field K] [Field Ω]
    [Algebra ℂ K] [Algebra ℂ Ω] (y : I → K)
    (generate : IntermediateField.adjoin ℂ (Set.range y) = ⊤)
    (f g : K →ₐ[ℂ] Ω) (same : ∀ i, f (y i) = g (y i)) (z : K) : f z = g z := by
  have hz : z ∈ IntermediateField.adjoin ℂ (Set.range y) := by rw [generate]; trivial
  apply IntermediateField.adjoin_induction ℂ (motive := fun w _ => f w = g w) _ _ _ _ _ hz
  · rintro _ ⟨i, rfl⟩
    exact same i
  · intro c
    rw [f.commutes, g.commutes]
  · intro x w _ _ hx hw
    rw [map_add, map_add, hx, hw]
  · intro x _ hx
    rw [map_inv₀, map_inv₀, hx]
  · intro x w _ _ hx hw
    rw [map_mul, map_mul, hx, hw]

theorem period_hilbert_of_coordinates {Ω G : Type} [Field Ω] [Algebra ℂ Ω] [Group G]
    (σ : G →* (Ω ≃ₐ[ℂ] Ω)) (H : Subgroup G) (N : ℕ → Subgroup G)
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, Algebra ℂ (K n)]
    (pull : ∀ n, (G ⧸ (H ⊔ N n)) → (K n →ₐ[ℂ] Ω))

    {I : ℕ → Type} [∀ n, Fintype (I n)] (y : ∀ n, I n → K n)
    (generate : ∀ n, IntermediateField.adjoin ℂ (Set.range (y n)) = ⊤)
    (coords : ∀ n (g : G) s i, σ g (pull n s (y n i)) = pull n (g • s) (y n i))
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
  refine period_hilbert_fields σ H N pull ?_ y generate positive hm X D U V
    embedU embedV p q dp dq hu hv
  intro n g s z
  exact tower_pullback_ext (y n) (generate n)
    ((σ g).toAlgHom.comp (pull n s)) (pull n (g • s)) (coords n g s) z

end Q473Plus.Cad
