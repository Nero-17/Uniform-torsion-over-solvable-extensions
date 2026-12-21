import K01
namespace Q473Plus.Lie.Grid.Model
variable {R K M N : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Module K N] [IsScalarTower R K N]
def intersection66 (j : M →ₗ[R] N) (V : Submodule K N) : Submodule R M :=
  (V.restrictScalars R).comap j
theorem intersection_cancel66 (j : M →ₗ[R] N) (V : Submodule K N)
    (p : R) (hp : algebraMap R K p ≠ 0) (n : ℕ) (e : M)
    (he : j e ∈ V) (hd : ∃ x : M, e = p^n • x) :
    ∃ x ∈ intersection66 j V, e = p^n • x := by
  obtain ⟨x, rfl⟩ := hd
  refine ⟨x, ?_, rfl⟩
  change j x ∈ V
  rw [map_smul, ← IsScalarTower.algebraMap_smul K (p^n) (j x), map_pow] at he
  have h := V.smul_mem ((algebraMap R K p ^ n)⁻¹) he
  rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero n hp), one_smul] at h
theorem intersection_errors66 (j : M →ₗ[R] N) (V : Submodule K N)
    (p : R) (hp : algebraMap R K p ≠ 0) (B : Submodule R M)
    (a b C D : ℕ) (ha : b + 1 + max C D ≤ a)
    (hB : ∀ x ∈ intersection66 j V, p^(2*a+b) • x ∈ B)
    (e f : M) (he : j e ∈ V) (hf : j f ∈ V)
    (ce : ∃ x : M, e = p^(3*a-C) • x)
    (cf : ∃ x : M, f = p^(4*a-D) • x) :
    (∃ x ∈ B, e = p • x) ∧ (∃ y ∈ B, f = p • y) :=
  Audit.K01.both_errors_mod_bracket p (intersection66 j V) B a b C D ha hB
    (intersection_cancel66 j V p hp _ e he ce)
    (intersection_cancel66 j V p hp _ f hf cf)
end Q473Plus.Lie.Grid.Model
