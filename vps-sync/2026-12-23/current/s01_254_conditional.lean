import Mathlib

open LieModule

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

def derivedSpan254 (P : Submodule R L) : Submodule R L :=
  Submodule.span R {z : L | ∃ x ∈ P, ∃ y ∈ P, ⁅x, y⁆ = z}

theorem fixed_lattice_derived_power_254 (ℓ : R) (a b : ℕ) (P Q : Submodule R L)
    (ha : ∀ x ∈ P, ℓ ^ a • x ∈ derivedSpan254 P)
    (hb : ∀ x ∈ P, ℓ ^ b • x ∈ Q) :
    ∀ x ∈ P, ℓ ^ (2 * b + a) • x ∈ derivedSpan254 Q := by
  let f : L →ₗ[R] L := (ℓ ^ b * ℓ ^ b) • LinearMap.id
  have h : derivedSpan254 P ≤ (derivedSpan254 Q).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, v, hv, rfl⟩
    change (ℓ ^ b * ℓ ^ b) • ⁅u, v⁆ ∈ derivedSpan254 Q
    apply Submodule.subset_span
    refine ⟨_, hb u hu, _, hb v hv, ?_⟩
    rw [smul_lie, lie_smul, mul_smul]
  intro x hx
  rw [two_mul, pow_add, pow_add, mul_smul]
  exact h (ha x hx)
