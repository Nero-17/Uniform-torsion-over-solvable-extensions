import Q473VolumeJointImageUpper
import Q473VolumeImageKernelSumUpper

open Filter Module Polynomial
namespace Q473Plus.Cad

theorem volume_joint_kernel_upper {I : Type} [Fintype I]
    (r : ℕ) (d e : I → ℕ) (q : Polynomial ℝ) (m : ℕ → ℕ)
    (A H : ℕ → Type) [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    [∀ k, FiniteDimensional ℂ (A k)]
    [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)]
    [∀ k, FiniteDimensional ℂ (H k)]
    (W Z : I → ℕ → ℕ → Type)
    [∀ i j k, AddCommGroup (W i j k)] [∀ i j k, Module ℂ (W i j k)]
    [∀ i j k, AddCommGroup (Z i j k)] [∀ i j k, Module ℂ (Z i j k)]
    [∀ i j k, FiniteDimensional ℂ (Z i j k)]
    (ρ : ∀ i j k, A k →ₗ[ℂ] W i j k)
    (nest : ∀ i j k, LinearMap.ker (ρ i (j+1) k) ≤ LinearMap.ker (ρ i j k))
    (zero : ∀ i, ∀ᶠ k in atTop, ρ i 0 k = 0)
    (base : ∀ᶠ k in atTop, (finrank ℂ (H k) : ℝ) = q.eval (m k : ℝ))
    (principal : ∀ i j k,
      LinearMap.ker (volumeImageTransition (ρ i j k) (ρ i (j+1) k) (nest i j k))
        →ₗ[ℂ] (Fin (d i) → H k))
    (support : ∀ i j k, LinearMap.ker (principal i j k) →ₗ[ℂ] Z i j k)
    (err : I → ℕ → Polynomial ℝ)
    (low : ∀ i, ∀ j < e i, (err i j).degree < (r : WithBot ℕ))
    (bound : ∀ i, ∀ j < e i, ∀ᶠ k in atTop, Function.Injective (support i j k) ∧
      (finrank ℂ (Z i j k) : ℝ) ≤ (err i j).eval (m k : ℝ)) :
    ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (finrank ℂ (LinearMap.range (LinearMap.pi
        (fun i => (ρ i (e i) k).rangeRestrict))) : ℝ) ≤
        ((∑ i, e i * d i : ℕ) : ℝ) * q.eval (m k : ℝ) + E.eval (m k : ℝ) := by
  refine volume_joint_image_upper r q m e d A
    (fun i k => ↥(LinearMap.range (ρ i (e i) k)))
    (fun k i => (ρ i (e i) k).rangeRestrict) ?_
  intro i
  obtain ⟨hdeg, hbound⟩ := volumeImageKernelSumUpper r (d i) (e i) q m A H
    (W i) (Z i) (ρ i) (nest i) (zero i) base (principal i) (support i)
    (err i) (low i) (bound i)
  refine ⟨∑ j ∈ Finset.range (e i), err i j, hdeg, ?_⟩
  filter_upwards [hbound] with k hk
  have onto : Function.Surjective (ρ i (e i) k).rangeRestrict := by
    rintro ⟨_, a, rfl⟩
    exact ⟨a, rfl⟩
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Nat.cast_mul]
  exact hk

#print axioms volume_joint_kernel_upper
end Q473Plus.Cad
