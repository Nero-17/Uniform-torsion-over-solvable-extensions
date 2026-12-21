import ComponentSeparate68
import Q473StrataReviewW

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.FiniteProof
set_option backward.isDefEq.respectTransparency false

theorem spreadTopComponents72 {X B : Scheme.{0}} [IsIntegral B]
    (p : X ⟶ B) [LocallyOfFinitePresentation p] {I : Type} [Finite I]
    (C : I → Set ↥(pullback p (B.fromSpecStalk (genericPoint B))))
    (η : I → ↥(pullback p (B.fromSpecStalk (genericPoint B))))
    (generic : ∀ i, closure ({η i} : Set _) = C i)
    (distinct : ∀ i j, i ≠ j → ¬ C i ⊆ C j)
    (cover : ∀ x, ∃ i, x ∈ C i) (d : ℕ)
    (hit : ∀ i, ¬ topologicalKrullDim ↥(C i) < d.pred →
      η i ∈ (pullback.snd p (B.fromSpecStalk (genericPoint B))).smoothLocus) :
    ∃ V : {i // ¬ topologicalKrullDim ↥(C i) < d.pred} → X.Opens,
      (∀ i, Smooth ((V i).ι ≫ p)) ∧
      (∀ i, pullback.fst p (B.fromSpecStalk (genericPoint B)) (η i.val) ∈ V i) ∧
      (∀ i, (pullback.fst p (B.fromSpecStalk (genericPoint B))) ⁻¹' (V i : Set X) ⊆ C i.val) ∧
      ∀ i j, i ≠ j → ∀ x : ↥(pullback p (B.fromSpecStalk (genericPoint B))),
        pullback.fst p (B.fromSpecStalk (genericPoint B)) x ∈ V i →
        pullback.fst p (B.fromSpecStalk (genericPoint B)) x ∉ V j := by
  classical
  let b := B.fromSpecStalk (genericPoint B)
  let locus (i : I) : Set ↥(C i) :=
    if topologicalKrullDim ↥(C i) < d.pred then Set.univ
    else Subtype.val ⁻¹' ((pullback.snd p b).smoothLocus : Set _)
  have op (i : I) : IsOpen (locus i) := by
    unfold locus
    split
    · exact isOpen_univ
    · exact (pullback.snd p b).smoothLocus.isOpen.preimage continuous_subtype_val
  have ne (i : I) : (locus i).Nonempty := by
    have hη : η i ∈ C i := by
      rw [← generic i]
      exact subset_closure (Set.mem_singleton _)
    refine ⟨⟨η i, hη⟩, ?_⟩
    unfold locus
    split
    · exact Set.mem_univ _
    · next h => exact hit i h
  obtain ⟨U, ou, hu, sub, inside, sep, _, _⟩ :=
    separateComponentLoci68 C η generic distinct cover locus op ne
  let J := {i // ¬ topologicalKrullDim ↥(C i) < d.pred}
  have sm (i : J) : U i.val ⊆ (pullback.snd p b).smoothLocus := by
    intro x hx
    have h := inside i.val (show (⟨x, sub i.val hx⟩ : ↥(C i.val)) ∈
      Subtype.val ⁻¹' U i.val from hx)
    rw [show locus i.val = _ from if_neg i.property] at h
    exact h
  obtain ⟨V, hv, eq, dis⟩ := spreadSeparatedOpens68 p (fun i : J => U i.val)
    (fun i => ou i.val) sm (fun i j hij => sep i.val j.val (fun e => hij (Subtype.ext e)))
  refine ⟨V, hv, fun i => (Set.ext_iff.mp (eq i) _).mpr (hu i.val), ?_, dis⟩
  intro i
  rw [eq i]
  exact sub i.val

#print axioms spreadTopComponents72
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
