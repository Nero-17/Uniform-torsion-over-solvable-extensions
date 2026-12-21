import Q473StrataReviewY
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency false

theorem shrinkActualComponents86 {X B : Scheme.{0}} [IsIntegral B]
    (p : X ⟶ B) [LocallyOfFinitePresentation p] [QuasiCompact p]
    [NoetherianSpace X] [CompactSpace B] [QuasiSeparatedSpace B]
    [NoetherianSpace ↥(pullback p (B.fromSpecStalk (genericPoint B)))]
    (parent : B.Opens) (mem : genericPoint B ∈ parent) (d : ℕ)
    (hit : ∀ C : ↥(irreducibleComponents ↥(pullback p (B.fromSpecStalk (genericPoint B)))),
      ¬ topologicalKrullDim ↥C.val < d.pred →
      C.property.1.genericPoint ∈ (pullback.snd p (B.fromSpecStalk (genericPoint B))).smoothLocus) :
    ∃ (V : {C : ↥(irreducibleComponents ↥(pullback p (B.fromSpecStalk (genericPoint B)))) //
      ¬ topologicalKrullDim ↥C.val < d.pred} → X.Opens) (W : B.Opens),
      genericPoint B ∈ W ∧ W ≤ parent ∧ (∀ i, Smooth ((V i).ι ≫ p)) ∧
      (∀ i, pullback.fst p (B.fromSpecStalk (genericPoint B)) i.val.property.1.genericPoint ∈
        ((V i : Set X) ∩ p ⁻¹' (W : Set B))) ∧
      (∀ i, (pullback.fst p (B.fromSpecStalk (genericPoint B))) ⁻¹'
        ((V i : Set X) ∩ p ⁻¹' (W : Set B)) ⊆ i.val.val) ∧
      ∀ i j, i ≠ j → Disjoint ((V i : Set X) ∩ p ⁻¹' (W : Set B))
        ((V j : Set X) ∩ p ⁻¹' (W : Set B)) := by
  classical
  let Y := pullback p (B.fromSpecStalk (genericPoint B))
  have hf : (irreducibleComponents ↥Y).Finite := NoetherianSpace.finite_irreducibleComponents
  letI := hf.fintype
  refine shrinkTopComponents76 p parent mem (fun C : ↥(irreducibleComponents ↥Y) => C.val)
    (fun C => C.property.1.genericPoint) ?_ ?_ ?_ d hit
  · intro C
    exact C.property.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ C.property)
  · intro C D h sub
    exact h (Subtype.ext (Set.Subset.antisymm sub (C.property.2 D.property.1 sub)))
  · intro x
    exact ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩,
      mem_irreducibleComponent⟩

#print axioms shrinkActualComponents86
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
