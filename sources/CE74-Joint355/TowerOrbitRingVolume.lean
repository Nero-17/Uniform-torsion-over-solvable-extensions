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

theorem orbit_ring_volume {Ω G : Type} [Field Ω] [Algebra ℂ Ω] [Group G]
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
    (V W : ∀ n, ℕ → Submodule ℂ (R n))
    [∀ n k, FiniteDimensional ℂ (W n k)]
    (divides : ∀ n k f, x n * f ∈ W n k ↔ f ∈ V n k)
    (lift : ∀ n k, (X n k).regular →ₗ[ℂ] W n k)
    (chart : ∀ n k i j, (D n k).x i ≠ 0 → (D n k).v i j ≠ 0 →
      ∃ e : R n →ₐ[ℂ] Algebra.adjoin ℂ (insert ((D n k).v i j)⁻¹
        (Set.range fun t => (D n k).x t / (D n k).x i)),
        e (x n) = (D n k).h i j ∧ ∀ z, ∃ c, (D n k).a i j z = e (lift n k z) * c)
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
  let f := fun n k => (Ideal.Quotient.mkₐ ℂ (Ideal.span {x n})).toLinearMap.comp (W n k).subtype
  have h n := tower_restriction_polynomial m (fun k => ↥(LinearMap.ker (f n k)))
    (fun k => ↥(W n k)) (fun k => ↥(LinearMap.range (f n k)))
    (Eventually.of_forall fun k => tower_range_sequence (f n k))
    (p n) ((p n).comp (Polynomial.X - 1)) r (dp n)
    (tower_hilbert_shift (p n) r (dp n)).1 (tower_hilbert_shift (p n) r (dp n)).2.symm
    (hw n) (by
      filter_upwards [hv n] with k hk
      obtain ⟨i, hi, he⟩ := tower_coordinate_exact_ring (x n) (V n k) (W n k) (hx n) (divides n k)
      unfold f
      rw [← he, LinearMap.finrank_range_of_inj hi, hk, Polynomial.eval_comp]
      simp)
  refine geometric_regular_divisor (K := K) (r := r) (ι := ι) (m := m)
    (Maps := fun n => {f : P → Quotient (MulAction.orbitRel (↥(H ⊔ N n)) P) //
      Function.Surjective f}) σ H N
    (fun n => ⟨fun x => Quotient.mk (MulAction.orbitRel (↥(H ⊔ N n)) P) x, orbit_projection_surjective (P := P) (H ⊔ N n)⟩)
    (fun n f g => ⟨fun x => f.val (g • x), orbit_translate_surjective f.val f.property g⟩)
    star contra ?_ y generate positive hm X (fun n k => (D n k).trim)
    (fun n k => ↥(LinearMap.range (f n k)))
    (fun n => Eventually.of_forall fun k => (D n k).ring_image_embedding (x n) (W n k) (lift n k) (chart n k))
    (fun n => p n - (p n).comp (Polynomial.X - 1)) q (fun n => (h n).1) dq
    (fun n => (h n).2) ample hilbert
    J ord A E mulord member
    (fun n => tower_divisor_unit_section (ord n) (A n) (E n) (mulord n) (dominates n)) regular
  intro n g hg
  apply Subtype.ext
  funext x
  apply Quotient.sound
  exact ⟨⟨g, hg⟩, rfl⟩
end Q473Plus.Cad


