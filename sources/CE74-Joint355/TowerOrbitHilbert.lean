import TowerDivisorActual
import TowerHilbertRestriction
import TowerOrbitApply
import TowerDivisorMultiple
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

set_option synthInstance.maxHeartbeats 450000
set_option maxHeartbeats 2400000

theorem orbit_hilbert_restriction {Ω G : Type} [Field Ω] [Algebra ℂ Ω] [Group G]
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
    (U : ℕ → ℕ → Type)
    [∀ n k, AddCommGroup (U n k)] [∀ n k, Module ℂ (U n k)]
    [∀ n k, FiniteDimensional ℂ (U n k)]
    (data : ∀ n k, Nonempty (RestrictionRealization (D n k) (U n k)))
    (p q : ℕ → Polynomial ℝ)
    (dp : ∀ n, (p n).natDegree ≤ r) (dq : ∀ n, (q n).natDegree ≤ r+1)
    (hu : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (U n k) : ℝ) = (p n).eval (m k : ℝ))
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
  refine geometric_hilbert_restriction (K := K) (r := r) (ι := ι) (m := m)
    (Maps := fun n => {f : P → Quotient (MulAction.orbitRel (↥(H ⊔ N n)) P) //
      Function.Surjective f}) σ H N
    (fun n => ⟨fun x => Quotient.mk (MulAction.orbitRel (↥(H ⊔ N n)) P) x, orbit_projection_surjective (P := P) (H ⊔ N n)⟩)
    (fun n f g => ⟨fun x => f.val (g • x), orbit_translate_surjective f.val f.property g⟩)
    star contra ?_ y generate positive hm X D U data p q dp dq hu ample hilbert
    J ord A E mulord member
    (fun n => tower_divisor_unit_section (ord n) (A n) (E n) (mulord n) (dominates n)) regular
  intro n g hg
  apply Subtype.ext
  funext x
  apply Quotient.sound
  exact ⟨⟨g, hg⟩, rfl⟩
end Q473Plus.Cad

