import Mathlib

namespace Q473.Fiber879

/-- A generator detected by the fiber map stays nonzero in every frame. -/
theorem exists_generator_nonzero_in_every_frame
    {R k M I : Type*} [CommRing R] [Field k] [Algebra R k]
    [AddCommGroup M] [Module R M] [Finite I]
    (t : I → M) (ht : Submodule.span R (Set.range t) = ⊤)
    (φ : M →ₗ[R] k) (hφ : φ ≠ 0) :
    ∃ i : I, φ (t i) ≠ 0 ∧ ∀ u : kˣ, (u : k) * φ (t i) ≠ 0 := by
  have detected : ∃ i : I, φ (t i) ≠ 0 := by
    by_contra! hall
    have hker : Submodule.span R (Set.range t) ≤ LinearMap.ker φ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact LinearMap.mem_ker.mpr (hall i)
    rw [ht] at hker
    apply hφ
    apply LinearMap.ext
    intro m
    exact LinearMap.mem_ker.mp (hker (show m ∈ (⊤ : Submodule R M) from trivial))
  obtain ⟨i, hi⟩ := detected
  exact ⟨i, hi, fun u => mul_ne_zero u.ne_zero hi⟩

end Q473.Fiber879
