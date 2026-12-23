import Mathlib

namespace Q473.CE74.Values2138

variable {R O M : Type*} [CommRing R] [CommRing O] [Algebra R O]
    [AddCommGroup M] [Module R M] [Module O M]

theorem scalar_extension_values (L : Submodule R M) (φ : M →ₗ[O] O)
    (f : L → R) (hf : ∀ x : L, φ x = algebraMap R O (f x)) :
    (Submodule.span O (L : Set M)).map φ =
      Ideal.span (algebraMap R O '' Set.range f) ∧
    ∀ (p : O) (j : ℕ) (x : M), p^j • x ∈ Submodule.span O (L : Set M) →
      p^j * φ x ∈ Ideal.span (algebraMap R O '' Set.range f) := by
  have im : φ '' (L : Set M) = algebraMap R O '' Set.range f := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, (hf ⟨x, hx⟩).symm⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, x.property, hf x⟩
  have eq : (Submodule.span O (L : Set M)).map φ =
      Ideal.span (algebraMap R O '' Set.range f) := by
    rw [Submodule.map_span, im] <;> rfl
  refine ⟨eq, ?_⟩
  intro p j x hx
  rw [← eq]
  exact ⟨p^j • x, hx, by rw [map_smul, smul_eq_mul]⟩

end Q473.CE74.Values2138
