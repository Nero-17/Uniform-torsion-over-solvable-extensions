import Q473VolumeJointKernelUpper
import Q473VolumeCenterMarkedRank
open Filter Module Polynomial
namespace Q473Plus.Cad
theorem volume_joint_center_upper
    {S C R K : Type} [Fintype S] [Fintype C] [CommRing R] [Field K]
    [Algebra R K] [Algebra R ℂ]
    {M U D B : C → Type} [∀ c, AddCommGroup (M c)] [∀ c, Module R (M c)]
    [∀ c, AddCommGroup (U c)] [∀ c, Module K (U c)]
    [∀ c, CommRing (D c)] [∀ c, Algebra ℂ (D c)]
    [∀ c, Fintype (D c →ₐ[ℂ] ℂ)] [∀ c, Fintype (B c)]
    (basis : ∀ c, Module.Basis (B c) R (M c))
    (generic : ∀ c, TensorProduct R K (M c) ≃ₗ[K] U c)
    (closed : ∀ c, TensorProduct R ℂ (M c) ≃ₗ[ℂ] D c)
    (evaluation : ∀ c, D c ≃ₐ[ℂ] ((D c →ₐ[ℂ] ℂ) → ℂ))
    (e : C → ℕ) (center : S → Σ c, (D c →ₐ[ℂ] ℂ))
    (chart : ∀ c (p : D c →ₐ[ℂ] ℂ), Fin (e c) ≃ {s // center s = ⟨c,p⟩})
    (mark : C → Prop) [DecidablePred mark]
    (r : ℕ) (q : Polynomial ℝ) (m : ℕ → ℕ)
    (A H : ℕ → Type) [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    [∀ k, FiniteDimensional ℂ (A k)]
    [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)]
    [∀ k, FiniteDimensional ℂ (H k)]
    (W Z : ↥(Finset.univ.filter mark) → ℕ → ℕ → Type)
    [∀ i j k, AddCommGroup (W i j k)] [∀ i j k, Module ℂ (W i j k)]
    [∀ i j k, AddCommGroup (Z i j k)] [∀ i j k, Module ℂ (Z i j k)]
    [∀ i j k, FiniteDimensional ℂ (Z i j k)]
    (ρ : ∀ i j k, A k →ₗ[ℂ] W i j k)
    (nest : ∀ i j k, LinearMap.ker (ρ i (j+1) k) ≤ LinearMap.ker (ρ i j k))
    (zero : ∀ i, ∀ᶠ k in atTop, ρ i 0 k = 0)
    (base : ∀ᶠ k in atTop, (finrank ℂ (H k) : ℝ) = q.eval (m k : ℝ))
    (principal : ∀ i j k,
      LinearMap.ker (volumeImageTransition (ρ i j k) (ρ i (j+1) k) (nest i j k))
        →ₗ[ℂ] (Fin (finrank K (U i.val)) → H k))
    (support : ∀ i j k, LinearMap.ker (principal i j k) →ₗ[ℂ] Z i j k)
    (err : ↥(Finset.univ.filter mark) → ℕ → Polynomial ℝ)
    (low : ∀ i : ↥(Finset.univ.filter mark), ∀ j < e i.val, (err i j).degree < (r : WithBot ℕ))
    (bound : ∀ i : ↥(Finset.univ.filter mark), ∀ j < e i.val, ∀ᶠ k in atTop, Function.Injective (support i j k) ∧
      (finrank ℂ (Z i j k) : ℝ) ≤ (err i j).eval (m k : ℝ)) :
    ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (finrank ℂ (LinearMap.range (LinearMap.pi
        (fun i => (ρ i (e i.val) k).rangeRestrict))) : ℝ) ≤
        ((Finset.univ.filter fun s : S => mark (center s).1).card : ℝ) * q.eval (m k : ℝ) + E.eval (m k : ℝ) := by
  classical
  have mass := volume_center_marked_rank basis generic closed evaluation e center chart mark
  rw [← Finset.sum_filter] at mass
  have attached : (∑ i : ↥(Finset.univ.filter mark), e i.val * finrank K (U i.val)) =
      ∑ i ∈ Finset.univ.filter mark, e i * finrank K (U i) :=
    Finset.sum_attach _ (fun i => e i * finrank K (U i))
  rw [mass, ← attached]
  exact volume_joint_kernel_upper r (fun i : ↥(Finset.univ.filter mark) => finrank K (U i.val))
    (fun i => e i.val) q m A H W Z ρ nest zero base principal support err low bound

#print axioms volume_joint_center_upper
end Q473Plus.Cad
