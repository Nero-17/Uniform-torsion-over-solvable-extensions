import TowerOrbitRingVolume
import TowerGradedDomain
import TowerRingChart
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

theorem orbit_graded_volume {Ω G : Type} [Field Ω] [Algebra ℂ Ω] [Group G]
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
    (R : ℕ → Type) [∀ n, CommRing (R n)] [∀ n, Algebra ℂ (R n)]
    (x : ∀ n, R n) (hx : ∀ n, Function.Injective (fun a : R n => x n * a))
    (W : ∀ n, ℕ → Submodule ℂ (R n))
    [∀ n k, FiniteDimensional ℂ (W n k)]
    (decomp : ∀ n (a : R n), ∃ (s : Finset ℕ) (f : ℕ → R n),
      (∀ i, f i ∈ W n i) ∧ a = ∑ i ∈ s, f i)
    (proj : ∀ n, ℕ → R n →+ R n)
    (same : ∀ n i a, a ∈ W n i → proj n i a = a)
    (other : ∀ n i j a, i ≠ j → a ∈ W n j → proj n i a = 0)
    (shift : ∀ n i a, a ∈ W n i → x n * a ∈ W n (i + 1))
    (pos : ∀ k, 0 < m k)
    (lift : ∀ n k, (X n k).regular →ₗ[ℂ] W n (m k))
    (chart : ∀ n k i j, (D n k).x i ≠ 0 → (D n k).v i j ≠ 0 →
      ∃ e : R n →ₐ[ℂ] Algebra.adjoin ℂ (insert ((D n k).v i j)⁻¹
        (Set.range fun t => (D n k).x t / (D n k).x i)),
        e (x n) = (D n k).h i j ∧ ∀ z, ∃ c, (D n k).a i j z = e (lift n k z) * c)
    (p q : ℕ → Polynomial ℝ)
    (dp : ∀ n, (p n).natDegree ≤ r+1)
    (dq : ∀ n, (q n).natDegree ≤ r+1)
    (hw : ∀ n, ∀ᶠ j in atTop, (finrank ℂ (W n j) : ℝ) = (p n).eval (j : ℝ))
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
  have h n := tower_hilbert_consecutive hm (fun j => ↥(W n j)) (p n) (hw n)
  refine orbit_ring_volume (K := K) (P := P) (r := r) (ι := ι) (m := m)
    σ H N star contra y generate positive hm X D R x hx
    (fun n k => W n (m k - 1)) (fun n k => W n (m k)) ?_ lift chart p q dp dq
    (fun n => (h n).1) (fun n => (h n).2) ample hilbert J ord A E mulord member dominates regular
  intro n k a
  have hdiv := mul_mem_succ_iff_of_homogeneous (W n) (decomp n) (proj n)
    (same n) (other n) (x n) (hx n) (shift n) (m k - 1) a
  rwa [Nat.sub_add_cancel (pos k)] at hdiv
end Q473Plus.Cad
