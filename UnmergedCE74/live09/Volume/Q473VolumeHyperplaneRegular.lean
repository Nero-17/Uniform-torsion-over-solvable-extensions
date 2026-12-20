import Q473VolumeHyperplaneQuotient
open Filter Module
namespace Q473Plus.Cad

theorem hyperplane_local_injective
    {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module ℂ U] [Module ℂ V]
    (mul : U →ₗ[ℂ] V) {J : Type} {R : J → Type} [∀ j, CommRing (R j)]
    (z : ∀ j, R j) (regular : ∀ j, ∀ a : R j, z j * a = 0 → a = 0)
    (src : ∀ j, U → R j) (dst : ∀ j, V → R j)
    (separate : ∀ x y, (∀ j, src j x = src j y) → x = y)
    (chart : ∀ j x, dst j (mul x) = z j * src j x) :
    Function.Injective mul := by
  intro x y h
  apply separate
  intro j
  apply sub_eq_zero.mp
  apply regular
  rw [mul_sub, ← chart, ← chart, h, sub_self]

theorem hyperplane_local_difference_chain (r : ℕ)
    (S : ℕ → ℕ → Type) [∀ i k, AddCommGroup (S i k)]
    [∀ i k, Module ℂ (S i k)] [∀ i k, FiniteDimensional ℂ (S i k)]
    {J : ℕ → Type} {R : ∀ i, J i → Type} [∀ i j, CommRing (R i j)]
    (z : ∀ i j, R i j)
    (regular : ∀ i < r, ∀ j, ∀ a : R i j, z i j * a = 0 → a = 0)
    (chart : ∀ i k j, S i k → R i j)
    (separate : ∀ i k x y, (∀ j, chart i k j x = chart i k j y) → x = y)
    (models : ∀ i < r, ∀ᶠ k in atTop,
      ∃ (mul : S i k →ₗ[ℂ] S i (k+1)) (res : S i (k+1) →ₗ[ℂ] S (i+1) (k+1))
        (identify : (S i (k+1) ⧸ LinearMap.range mul) ≃ₗ[ℂ] S (i+1) (k+1)),
        (∀ j x, chart i (k+1) j (mul x) = z i j * chart i k j x) ∧
        ∀ t, identify ((LinearMap.range mul).mkQ t) = res t)
    (p : ℕ → Polynomial ℝ)
    (hilb : ∀ i ≤ r, ∀ᶠ k in atTop, (finrank ℂ (S i k) : ℝ) = (p i).eval (k : ℝ)) :
    ∀ i < r, ∀ᶠ k : ℕ in atTop, (p i).eval ((k : ℝ)+1) - (p i).eval (k : ℝ) =
      (p (i+1)).eval ((k : ℝ)+1) := by
  refine hyperplane_quotient_polynomial_chain r S ?_ p hilb
  intro i hi
  filter_upwards [models i hi] with k hk
  obtain ⟨mul, res, identify, localMul, compat⟩ := hk
  exact ⟨mul, res, identify, hyperplane_local_injective mul (z i) (regular i hi)
    (chart i k) (chart i (k+1)) (separate i k) localMul, compat⟩

end Q473Plus.Cad
