import Q473Plus.Exact.Bracket

namespace Q473Plus.Exact

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Paper lines 254–257. The input lattice is the rationally perfect term.
The conclusion applies also to a sequence containing its successive brackets. -/
theorem fixed_lattice_derived_power_254
    (B : M →ₗ[R] M →ₗ[R] M) (L : ℕ → Submodule R M) (p : R) (a : ℕ)
    (base : ∀ x ∈ L 0, p ^ a • x ∈ bracketSpan B (L 0))
    (step : ∀ i, bracketSpan B (L i) ≤ L (i + 1)) :
    ∀ i : ℕ, ∀ x ∈ L 0, p ^ (a * (2 ^ i - 1)) • x ∈ L i := by
  intro i
  induction i with
  | zero =>
    intro x hx
    simpa using hx
  | succ i ih =>
    have scaled : bracketSpan B (L 0) ≤
        (L (i + 1)).comap
          ((p ^ (a * (2 ^ i - 1)) * p ^ (a * (2 ^ i - 1))) •
            (LinearMap.id : M →ₗ[R] M)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have h : B (p ^ (a * (2 ^ i - 1)) • x) (p ^ (a * (2 ^ i - 1)) • y)
          ∈ L (i + 1) :=
        step i (Submodule.subset_span ⟨_, ih x hx, _, ih y hy, rfl⟩)
      rw [map_smul, map_smul, LinearMap.smul_apply] at h
      change (p ^ (a * (2 ^ i - 1)) * p ^ (a * (2 ^ i - 1))) • B x y ∈ L (i + 1)
      rwa [mul_smul]
    intro x hx
    have e : 2 ^ (i + 1) - 1 = (2 ^ i - 1) + (2 ^ i - 1) + 1 := by
      have pos : 0 < (2 : ℕ) ^ i := by positivity
      rw [pow_succ]
      omega
    rw [e, Nat.mul_add, Nat.mul_add, Nat.mul_one, pow_add, pow_add, mul_smul]
    exact scaled (base x hx)

#print axioms fixed_lattice_derived_power_254

end Q473Plus.Exact
