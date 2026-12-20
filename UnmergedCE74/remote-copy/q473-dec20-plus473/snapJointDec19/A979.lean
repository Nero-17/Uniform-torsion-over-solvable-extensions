import Mathlib.AlgebraicGeometry.Birational.Dominant

open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

/-- Pull the exceptional locus back through the domain of definition,
including every point outside that domain. -/
theorem ce979_exceptional_pullback {W Y : Scheme.{0}}
    (p : W.PartialMap Y) [IsDominant p.hom]
    (C : Set Y) (closed : IsClosed C) (proper : C ≠ Set.univ)
    (points : Set W)
    (maps : ∀ x : p.domain, p.domain.ι x ∈ points → p.hom x ∈ C) :
    ∃ Z : Set W, IsClosed Z ∧ Z ≠ Set.univ ∧ points ⊆ Z ∧
      (Set.range p.domain.ι)ᶜ ⊆ Z := by
  have ne : Cᶜ.Nonempty := by
    by_contra h
    apply proper
    apply Set.eq_univ_of_forall
    intro y
    by_contra hy
    exact h ⟨y, hy⟩
  obtain ⟨_, hx, ⟨x, rfl⟩⟩ :=
    p.hom.denseRange.inter_open_nonempty _ closed.isOpen_compl ne
  have op := p.domain.ι.isOpenEmbedding.isOpenMap _
    (closed.isOpen_compl.preimage p.hom.continuous)
  refine ⟨(p.domain.ι '' (p.hom ⁻¹' Cᶜ))ᶜ, op.isClosed_compl, ?_, ?_, ?_⟩
  · intro eq
    have h : p.domain.ι x ∈ (p.domain.ι '' (p.hom ⁻¹' Cᶜ))ᶜ := by
      rw [eq]
      exact Set.mem_univ _
    exact h ⟨x, hx, rfl⟩
  · rintro _ hy ⟨z, hz, rfl⟩
    exact hz (maps z hy)
  · rintro _ hy ⟨z, _, rfl⟩
    exact hy ⟨z, rfl⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
