import Q473VolumeSharpChartProductLimit
open AlgebraicGeometry Module Filter Topology
namespace Q473Plus.Cad
theorem volume_envelope_product
    (Z : ℕ → Scheme.{0}) [∀ n, AlgebraicGeometry.IsIntegral (Z n)]
    [∀ n, Algebra ℂ (Z n).functionField]
    {A : ℕ → ℕ → Type} [∀ n k, AddCommGroup (A n k)] [∀ n k, Module ℂ (A n k)]
    [∀ n k, FiniteDimensional ℂ (A n k)]
    (generic : ∀ n k, A n k →ₗ[ℂ] (Z n).functionField)
    (faithful : ∀ n k, Function.Injective (generic n k))
    (d : ℕ → ℕ)
    {G : ℕ → Type} [∀ k, AddCommGroup (G k)] [∀ k, Module ℂ (G k)]
    {R : ℕ → ℕ → Type} [∀ n k, AddCommGroup (R n k)] [∀ n k, Module ℂ (R n k)]
    [∀ k, FiniteDimensional ℂ (G k)] [∀ n k, FiniteDimensional ℂ (R n k)]
    {K : Type} [Field K] [Algebra ℂ K] [∀ n, Module K (Z n).functionField] [∀ n, IsScalarTower ℂ K (Z n).functionField]
    (coeff : ∀ k, G k →ₗ[ℂ] K) (hcoeff : ∀ k, Function.Injective (coeff k))

    (basis : ∀ n, Fin (d n) → (Z n).functionField)
    (indep : ∀ n, LinearIndependent K (basis n))
    (cut : ∀ n k, G k →ₗ[ℂ] R n k)
    (products : ∀ n, ∀ᶠ k in atTop, ∀ i (a : LinearMap.ker (cut n k)),
      ∃ v, generic n k v = coeff k a.val • basis n i)
    : ∀ n, ∀ᶠ k in atTop, ∃ lo : ℕ,
      d n * lo ≤ finrank ℂ (A n k) ∧ finrank ℂ (G k) ≤ lo + finrank ℂ (R n k) := by
  classical
  intro n
  filter_upwards [products n] with k hk
  choose f hf using hk
  have lin : ∃ mul : Fin (d n) → LinearMap.ker (cut n k) →ₗ[ℂ] A n k,
      ∀ i a, generic n k (mul i a) = coeff k a.val • basis n i := by
    refine ⟨fun i => { toFun := f i, map_add' := ?_, map_smul' := ?_ }, hf⟩
    · intro a b
      apply faithful n k
      rw [hf, map_add, hf, hf, Submodule.coe_add, map_add, add_smul]
    · intro c a
      change f i (c • a) = c • f i a
      apply faithful n k
      rw [hf, map_smul, hf]
      change coeff k (c • a.val) • basis n i = c • (coeff k a.val • basis n i)
      rw [map_smul, smul_assoc]
  obtain ⟨mul, he⟩ := lin
  exact volume_generic_kernel_lower (cut n k) (coeff k) (hcoeff k) (map_zero (coeff k))
    (generic n k) (basis n) (indep n) mul he
#print axioms volume_envelope_product
end Q473Plus.Cad
