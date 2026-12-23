import Q473Plus.Exact.AtomPeriod
import Q473Plus.Exact.Bracket
namespace Q473Plus.Exact
open Module Filter Topology
variable {p : ℕ} [Fact p.Prime] {A V R : Type*} [LieRing A] [LieAlgebra ℚ_[p] A]
    [LieAlgebra.IsSemisimple ℚ_[p] A] [Fintype (SimpleIndex ℚ_[p] A)]
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] [Fintype R] [DecidableEq R]
    (E : A ≃ₗ[ℚ_[p]] V) (b : Basis R ℚ_[p] V)
local notation "Idx" => SimpleIndex ℚ_[p] A

theorem scaled_inner_383 (B : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V)
    (br : ∀ x y, B x y = E ⁅E.symm x,E.symm y⁆)
    (L : Submodule ℤ_[p] V) (k : ℤ)
    (inner : ∀ z : V, (∀ i j, ‖atomCoord E b i j z‖ ≤ ‖(p : ℚ_[p]) ^ k‖) →
      z ∈ bracketSpan B L)
    (d : Idx → ℤ) (x : V)
    (hx : ∀ i j, ‖atomCoord E b i j x‖ ≤ ‖(p : ℚ_[p]) ^ (2 * d i + k + 1)‖) :
    ∃ y ∈ bracketSpan B (L.map (depthScale E d)), x = p • y := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let y := (p : ℚ_[p])⁻¹ • x
  let z := depthScale E (-(d + d)) y
  have hz : z ∈ bracketSpan B L := by
    apply inner
    intro i j
    unfold z depthScale y
    rw [coord_diag, map_smul, smul_eq_mul, Pi.neg_apply, Pi.add_apply,
      norm_mul, norm_mul]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hx i j) (norm_nonneg _)) (norm_nonneg _)) ?_
    rw [← norm_mul, ← norm_mul]
    have heq : (p : ℚ_[p]) ^ (-(d i + d i)) *
        ((p : ℚ_[p])⁻¹ * (p : ℚ_[p]) ^ (2 * d i + k + 1)) = (p : ℚ_[p]) ^ k := by
      rw [← zpow_neg_one, ← zpow_add₀ hp, ← zpow_add₀ hp]
      exact congrArg (fun n : ℤ => (p : ℚ_[p]) ^ n) (by omega)
    exact le_of_eq (congrArg norm heq)
  refine ⟨y, ?_, ?_⟩
  · rw [bracketMap B L _ _ (depth_bracket E B br d)]
    refine ⟨z, hz, ?_⟩
    unfold z
    rw [depth_comp, add_neg_cancel]
    simpa [depthScale, Pi.one_def] using scale_one E y
  · rw [← Nat.cast_smul_eq_nsmul ℚ_[p]]
    exact (smul_inv_smul₀ hp x).symm

end Q473Plus.Exact
