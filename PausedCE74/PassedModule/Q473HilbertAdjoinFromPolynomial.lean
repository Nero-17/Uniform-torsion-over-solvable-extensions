import Q473HilbertBranchFromAdjoin
namespace Q473Plus.Effect.Payload
variable {K E : Type} [Field K] [Field E] [Algebra K E] {d : ℕ}

theorem hilbertAdjoinFromPolynomial473 (f : MvPolynomial (Fin d) K →ₐ[K] E)
    (hf : Function.Injective f) :
    ∃ (z : Fin d → E) (r : Algebra.adjoin K (Set.range z) →ₐ[K] MvPolynomial (Fin d) K),
      ∀ i, r ⟨z i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ = MvPolynomial.X i := by
  let z : Fin d → E := fun i => f (MvPolynomial.X i)
  have hle : Algebra.adjoin K (Set.range z) ≤ f.range := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, rfl⟩
  let e := AlgEquiv.ofInjective f hf
  let incl : Algebra.adjoin K (Set.range z) →ₐ[K] f.range := Subalgebra.inclusion hle
  refine ⟨z, e.symm.toAlgHom.comp incl, ?_⟩
  intro i
  let a : Algebra.adjoin K (Set.range z) :=
    ⟨z i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have he : incl a = e (MvPolynomial.X i) := by
    apply Subtype.ext
    rfl
  change e.symm (incl a) = MvPolynomial.X i
  rw [he, e.symm_apply_apply]

end Q473Plus.Effect.Payload
