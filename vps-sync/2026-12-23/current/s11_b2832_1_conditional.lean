import Mathlib

namespace Q473.CE74

/-- The geometric system has a nonzero section. Base change says the
images of ground-field sections span it over the extension field. -/
theorem pluricanonicalBasis2832
    {k K : Type*} [Field k] [Field K] [Algebra k K]
    (V W : ℕ → Type*) [∀ m, AddCommGroup (V m)] [∀ m, Module k (V m)]
    [∀ m, FiniteDimensional k (V m)]
    [∀ m, AddCommGroup (W m)] [∀ m, Module K (W m)]
    [∀ m, Module k (W m)]
    (extend : ∀ m, V m →ₗ[k] W m)
    (baseChange : ∀ m, Submodule.span K (Set.range (extend m)) = ⊤)
    (dim geomDim : ℕ → ℕ) (invariant : ∀ m, dim m = geomDim m)
    (n : ℕ) (big : ∃ m, 0 < m ∧ geomDim m = n ∧ ∃ w : W m, w ≠ 0) :
    ∃ m, 0 < m ∧ dim m = n ∧
      ∃ b : Module.Basis (Fin (Module.finrank k (V m))) k (V m), ∃ i, b i ≠ 0 := by
  obtain ⟨m, hm, hn, w, hw⟩ := big
  let b := Module.finBasis k (V m)
  refine ⟨m, hm, (invariant m).trans hn, b, ?_⟩
  by_contra h
  have hz : extend m = 0 := by
    apply b.ext
    intro i
    exact (h ⟨i, b.ne_zero i⟩).elim
  have le : Submodule.span K (Set.range (extend m)) ≤ (⊥ : Submodule K (W m)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    simp [hz]
  apply hw
  exact (Submodule.mem_bot K).mp (le (by rw [baseChange]; exact Submodule.mem_top))

end Q473.CE74

#print axioms Q473.CE74.pluricanonicalBasis2832
