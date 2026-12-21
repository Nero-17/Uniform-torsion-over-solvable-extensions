import ComponentSeparate68
import ComponentChevalley72

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open TopologicalSpace AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.FiniteProof
set_option backward.isDefEq.respectTransparency false

theorem shrinkTopComponents76 {X B : Scheme.{0}} [IsIntegral B]
    (p : X ⟶ B) [LocallyOfFinitePresentation p] [QuasiCompact p]
    [NoetherianSpace ↥X] [CompactSpace B] [QuasiSeparatedSpace B]
    (parent : B.Opens) (mem : genericPoint B ∈ parent) {I : Type} [Finite I]
    (C : I → Set ↥(pullback p (B.fromSpecStalk (genericPoint B))))
    (η : I → ↥(pullback p (B.fromSpecStalk (genericPoint B))))
    (generic : ∀ i, closure ({η i} : Set _) = C i)
    (distinct : ∀ i j, i ≠ j → ¬ C i ⊆ C j)
    (cover : ∀ x, ∃ i, x ∈ C i) (d : ℕ)
    (hit : ∀ i, ¬ topologicalKrullDim ↥(C i) < d.pred →
      η i ∈ (pullback.snd p (B.fromSpecStalk (genericPoint B))).smoothLocus) :
    ∃ (V : {i // ¬ topologicalKrullDim ↥(C i) < d.pred} → X.Opens) (W : B.Opens),
      genericPoint B ∈ W ∧ W ≤ parent ∧ (∀ i, Smooth ((V i).ι ≫ p)) ∧
      (∀ i, pullback.fst p (B.fromSpecStalk (genericPoint B)) (η i.val) ∈
        ((V i : Set X) ∩ p ⁻¹' (W : Set B))) ∧
      (∀ i, (pullback.fst p (B.fromSpecStalk (genericPoint B))) ⁻¹'
        ((V i : Set X) ∩ p ⁻¹' (W : Set B)) ⊆ C i.val) ∧
      ∀ i j, i ≠ j → Disjoint ((V i : Set X) ∩ p ⁻¹' (W : Set B))
        ((V j : Set X) ∩ p ⁻¹' (W : Set B)) := by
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
    unfold locus at h
    rw [if_neg i.property] at h
    exact h
  obtain ⟨V, W, hv, hw, le, dis, eq⟩ := componentChevalley72 p (fun i : J => U i.val)
    (fun i => ou i.val) sm (fun i j hij => sep i.val j.val (fun e => hij (Subtype.ext e))) parent mem
  refine ⟨V, W, hw, le, hv, fun i => (Set.ext_iff.mp (eq i) _).mpr (hu i.val), ?_, dis⟩
  intro i
  rw [eq i]
  exact sub i.val

#print axioms shrinkTopComponents76
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
