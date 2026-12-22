import Q473Plus.Effect.TrivialRefinement
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {I K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
  [IsClosedImmersion (prod.lift π g)]

include π in
theorem finite_refinement (D : X.Modules) (line : isLineModule D) :
    ∃ (n : live g → ℕ) (s : ∀ i, Fin (n i) → Γ(X,projectiveOpen g i)),
      (∀ i k, Nonempty (X.basicOpen (s i k))) ∧
      (∀ i, (⨆ k, X.basicOpen (s i k)) = projectiveOpen g i) ∧
      (⨆ j : Σ i, Fin (n i), X.basicOpen (s j.1 j.2)) = ⊤ ∧
      Nonempty (Σ i, Fin (n i)) ∧
      Nonempty (∀ j : Σ i, Fin (n i), SheafOfModules.over D (X.basicOpen (s j.1 j.2)) ≅
        SheafOfModules.unit _) := by
  choose n s hs cover triv using fun i => trivial_refinement D line (projective_affine g π i)
  have all : (⨆ j : Σ i, Fin (n i), X.basicOpen (s j.1 j.2)) = ⊤ := by
    rw [iSup_sigma]
    simp only [cover,projective_cover]
  have h : genericPoint X ∈ (⨆ j : Σ i, Fin (n i), X.basicOpen (s j.1 j.2)) := by
    rw [all]; trivial
  obtain ⟨j,_⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  exact ⟨n,s,hs,cover,all,⟨j⟩,⟨fun q => (triv q.1).some q.2⟩⟩
end
end Q473Plus.Effect.Payload
