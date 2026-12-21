import Mathlib
namespace Q473Plus.Effect.Payload

theorem polarLeafAlg277 {M A : Type} [Field M] [CommRing A]
    [Algebra M A] [FiniteDimensional M A] {a : ℕ}
    (P : (Fin a → M) → Prop) (c : Fin a → A)
    (realize : ∀ y, P y → ∃ φ : A →ₐ[M] M, ∀ i, φ (c i) = y i) :
    ∃ f : Fin a → Polynomial M, (∀ i, f i ≠ 0) ∧
      ∀ y, P y → ∀ i, (f i).eval (y i) = 0 := by
  by_cases h : ∃ y, P y
  · obtain ⟨z,hz⟩ := h
    obtain ⟨ψ,_⟩ := realize z hz
    letI : Nontrivial A := ⟨⟨0,1,fun h => zero_ne_one (α := M) (by simpa using congrArg ψ h)⟩⟩
    refine ⟨fun i => minpoly M (c i), ?_, ?_⟩
    · intro i
      exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral (c i))
    · intro y hy i
      obtain ⟨φ, hφ⟩ := realize y hy
      have he : φ.comp (Polynomial.aeval (c i)) =
          (Polynomial.aeval (y i) : Polynomial M →ₐ[M] M) := by
        ext
        simp [hφ]
      have heval : Polynomial.aeval (y i) (minpoly M (c i)) = 0 := by
        rw [← he, AlgHom.comp_apply, minpoly.aeval, map_zero]
      simpa [Polynomial.aeval_def] using heval
  · exact ⟨fun _ => 1,fun _ => one_ne_zero,fun y hy => (h ⟨y,hy⟩).elim⟩

#print axioms polarLeafAlg277
end Q473Plus.Effect.Payload
