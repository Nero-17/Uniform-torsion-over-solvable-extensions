import Q473StrataReducedStalk94
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem genericResidual101 {X B Z : Scheme.{0}} [IsIntegral B] (p : X ⟶ B)
    (j : Z ⟶ X) [IsClosedImmersion j] {ι : Type} (V : ι → X.Opens) (W : B.Opens)
    (h : Set.range j = (⋃ i, ((V i : Set ↥X) ∩ p ⁻¹' (W : Set ↥B)))ᶜ)
    (r : ℕ)
    (small : topologicalKrullDim ↥((⋃ i, (pullback.fst p (B.fromSpecStalk (genericPoint B))) ⁻¹'
      ((V i : Set ↥X) ∩ p ⁻¹' (W : Set ↥B)))ᶜ :
      Set ↥(pullback p (B.fromSpecStalk (genericPoint B)))) < r) :
    topologicalKrullDim ↥(pullback (j ≫ p) (B.fromSpecStalk (genericPoint B))) < r := by
  let b := B.fromSpecStalk (genericPoint B)
  let f := pullback.fst p b
  let q := pullback.fst (j ≫ p) b
  let g : pullback (j ≫ p) b ⟶ pullback p b :=
    pullback.lift (q ≫ j) (pullback.snd (j ≫ p) b) (by rw [Category.assoc]; exact pullback.condition)
  have eq : g ≫ f = q ≫ j := pullback.lift_fst _ _ _
  have eg : f ∘ g = j ∘ q := by
    funext y
    exact congrArg (fun m : pullback (j ≫ p) b ⟶ X => m y) eq
  have hg : IsInducing g := by
    apply (IsInducing.of_comp_iff f.isEmbedding.isInducing).mp
    rw [eg]
    exact j.isEmbedding.isInducing.comp q.isEmbedding.isInducing
  let u : ↥(pullback (j ≫ p) b) → ↥(f ⁻¹' Set.range j) :=
    fun y => ⟨g y, q y, (congrFun eg y).symm⟩
  have hu : IsInducing u := by
    apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
    exact hg
  have bound : topologicalKrullDim ↥(f ⁻¹' Set.range j) < r := by
    rw [h]
    simpa only [Set.preimage_compl, Set.preimage_iUnion, f, b] using small
  exact lt_of_le_of_lt hu.topologicalKrullDim_le bound

#print axioms genericResidual101
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
