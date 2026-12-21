import Q473StrataReviewS
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false

theorem spreadSeparatedOpens68 {X B : Scheme.{0}} [IsIntegral B]
    (p : X ⟶ B) [LocallyOfFinitePresentation p] {I : Type*}
    (U : I → Set ↥(pullback p (B.fromSpecStalk (genericPoint B))))
    (op : ∀ i, IsOpen (U i))
    (sm : ∀ i, U i ⊆ (pullback.snd p (B.fromSpecStalk (genericPoint B))).smoothLocus)
    (sep : ∀ i j, i ≠ j → Disjoint (U i) (U j)) :
    ∃ V : I → X.Opens, (∀ i, Smooth ((V i).ι ≫ p)) ∧
      (∀ i, (pullback.fst p (B.fromSpecStalk (genericPoint B))) ⁻¹' (V i : Set X) = U i) ∧
      ∀ i j, i ≠ j → ∀ x : ↥(pullback p (B.fromSpecStalk (genericPoint B))),
        pullback.fst p (B.fromSpecStalk (genericPoint B)) x ∈ V i →
        pullback.fst p (B.fromSpecStalk (genericPoint B)) x ∉ V j := by
  let b := B.fromSpecStalk (genericPoint B)
  have one (i : I) : ∃ W : X.Opens, Smooth (W.ι ≫ p) ∧
      (pullback.fst p b) ⁻¹' (W : Set X) = U i := by
    obtain ⟨A, ha, he⟩ := (pullback.fst p b).isEmbedding.isInducing.isOpen_iff.mp (op i)
    obtain ⟨W, _, hw, agree⟩ := retainedSmoothSpread p ⟨A, ha⟩
      (fun x hx => sm i ((Set.ext_iff.mp he x).mp hx))
    exact ⟨W, hw, Set.ext fun x => (agree x).trans (Set.ext_iff.mp he x)⟩
  choose V hv eq using one
  refine ⟨V, hv, eq, ?_⟩
  intro i j hij x hi hj
  exact Set.disjoint_left.mp (sep i j hij) ((Set.ext_iff.mp (eq i) x).mp hi)
    ((Set.ext_iff.mp (eq j) x).mp hj)

#print axioms spreadSeparatedOpens68
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
