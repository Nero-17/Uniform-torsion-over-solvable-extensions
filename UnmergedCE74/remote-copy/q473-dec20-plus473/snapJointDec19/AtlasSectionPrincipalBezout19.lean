import AtlasSectionPrincipal19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 4000000
theorem canonical_principal_bezout19 {K I : Type} [Field K]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of K))
    (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)]
    (n : live g → ℕ) (s : ∀ i, Fin (n i) → Γ(X,projectiveOpen g i))
    (cover : ∀ i, (⨆ k, X.basicOpen (s i k)) = projectiveOpen g i) :
    ∃ a : ∀ i, Fin (n i) → Γ(X,projectiveOpen g i), ∀ i, ∑ k, a i k * s i k = 1 := by
  classical
  have h : ∀ i, ∃ a : Fin (n i) → Γ(X,projectiveOpen g i), ∑ k, a k * s i k = 1 := by
    intro i
    have hs : Ideal.span (Set.range (s i)) = ⊤ := by
      apply (projective_affine g π i).iSup_basicOpen_eq_self_iff.mp
      refine le_antisymm (iSup_le fun j => X.basicOpen_le _) ?_
      refine (cover i).ge.trans (iSup_le fun j => ?_)
      exact le_iSup (fun k : Set.range (s i) => X.basicOpen k.val) ⟨s i j,Set.mem_range_self j⟩
    have hm : (1 : Γ(X,projectiveOpen g i)) ∈ Ideal.span (Set.range (s i)) := by
      rw [hs]; trivial
    simpa only [mul_comm] using (Ideal.mem_span_range_iff_exists_fun.mp hm)
  choose a ha using h
  exact ⟨a,ha⟩
#print axioms canonical_principal_bezout19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

