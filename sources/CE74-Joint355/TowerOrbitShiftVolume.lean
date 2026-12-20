import TowerOrbitImageVolume
import TowerCoordinateExact
import TowerHilbertShift
import TowerImageSequence
import TowerOrbitExactVolume
import TowerExactVolume
import TowerHilbertRestriction
import TowerOrbitApply
import TowerDivisorMultiple
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

set_option synthInstance.maxHeartbeats 450000
set_option maxHeartbeats 2400000

theorem orbit_shift_volume {Ω G : Type} [Field Ω] [Algebra ℂ Ω] [Group G]
    (σ : G →* (Ω ≃ₐ[ℂ] Ω)) (H : Subgroup G) (N : ℕ → Subgroup G)
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, Algebra ℂ (K n)]
    {P : Type} [MulAction G P]
    (star : ∀ n, {f : P → Quotient (MulAction.orbitRel (↥(H ⊔ N n)) P) //
      Function.Surjective f} → (K n →ₐ[ℂ] Ω))
    (contra : ∀ n (g : G) z, star n
      ⟨_, orbit_translate_surjective _ (orbit_projection_surjective (P := P) (H ⊔ N n)) g⁻¹⟩
        z = σ g (star n ⟨_, orbit_projection_surjective (H ⊔ N n)⟩ z))
    {I : ℕ → Type} [∀ n, Fintype (I n)] (y : ∀ n, I n → K n)
    (generate : ∀ n, IntermediateField.adjoin ℂ (Set.range (y n)) = ⊤)
    (positive : ∀ n, ∃ x : K n, Transcendental ℂ x)
    {ι : Type} {r : ℕ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (X : ℕ → ∀ k, Resolution ι (m k))
    (D : ∀ n k, LocalCoefficients ℂ
      (star n ⟨_, orbit_projection_surjective (H ⊔ N n)⟩).fieldRange (X n k).regular)
    (V W : ∀ n k, Submodule ℂ (MvPolynomial (Fin (D n k).r) ℂ))
    [∀ n k, FiniteDimensional ℂ (W n k)]
    (divides : ∀ n k f, MvPolynomial.X (D n k).o * f ∈ W n k ↔ f ∈ V n k)
    (lift : ∀ n k, (X n k).regular →ₗ[ℂ] W n k)
    (coeff : ∀ n k i j, (D n k).x i ≠ 0 → (D n k).v i j ≠ 0 → ∀ z,
      ∃ c, (D n k).a i j z = (D n k).ratioEval i j ((W n k).subtype (lift n k z)) * c)
    (p q : ℕ → Polynomial ℝ)
    (dp : ∀ n, (p n).natDegree ≤ r+1)
    (dq : ∀ n, (q n).natDegree ≤ r+1)
    (hw : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (W n k) : ℝ) = (p n).eval (m k : ℝ))
    (hv : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (V n k) : ℝ) = (p n).eval ((m k : ℝ) - 1))
    (ample : ∀ n k : ℕ, Submodule ℂ (star n ⟨_, orbit_projection_surjective (H ⊔ N n)⟩).fieldRange)
    [∀ n k, FiniteDimensional ℂ (ample n k)]
    (hilbert : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (ample n k) : ℝ) = (q n).eval (m k : ℝ))
    (J : ℕ → Type)
    (ord : ∀ n, J n → (star n ⟨_, orbit_projection_surjective (H ⊔ N n)⟩).fieldRange → ℤ)
    (A E : ∀ n, J n → ℤ)
    (mulord : ∀ n i x y, x ≠ 0 → y ≠ 0 →
      ord n i (x * y) = ord n i x + ord n i y)
    (member : ∀ n k x, x ∈ ample n k ↔
      x = 0 ∨ ∀ i, 0 ≤ ord n i x + (m k : ℤ) * A n i)
    (dominates : ∀ n i, E n i ≤ A n i)
    (regular : ∀ n k z, (D n k).g z ≠ 0 → ∀ i,
      0 ≤ ord n i ((D n k).g z) + (m k : ℤ) * E n i) :
    ∃ volume : ℕ → ℝ,
      (∀ n, ∀ t : ℝ, volume n < t → ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t) ∧
      ∀ n, (star n ⟨_, orbit_projection_surjective (H ⊔ N n)⟩).fieldRange.FG ∧
        (star n ⟨_, orbit_projection_surjective (H ⊔ N n)⟩).fieldRange ≠ ⊥ ∧
        RegularSectionCharts r m (X n) (star n ⟨_, orbit_projection_surjective (H ⊔ N n)⟩).fieldRange (volume n) ∧
        ∀ g ∈ H ⊔ N n, ∀ z ∈ (star n ⟨_, orbit_projection_surjective (H ⊔ N n)⟩).fieldRange, σ g z = z := by
  refine orbit_image_volume (K := K) (P := P) (r := r) (ι := ι) (m := m)
    σ H N star contra y generate positive hm X D
    (fun n k => ↥(W n k)) (fun n k => (W n k).subtype) lift coeff
    p (fun n => (p n).comp (Polynomial.X - 1)) q dp
    (fun n => (tower_hilbert_shift (p n) r (dp n)).1) dq
    (fun n => (tower_hilbert_shift (p n) r (dp n)).2.symm)
    hw ?_ ample hilbert J ord A E mulord member dominates regular
  intro n
  filter_upwards [hv n] with k hk
  obtain ⟨i, hi, he⟩ := tower_coordinate_exact (D n k).o (V n k) (W n k) (divides n k)
  unfold LocalCoefficients.hyperplaneImageMap
  rw [← he, LinearMap.finrank_range_of_inj hi, hk, Polynomial.eval_comp]
  simp
end Q473Plus.Cad
