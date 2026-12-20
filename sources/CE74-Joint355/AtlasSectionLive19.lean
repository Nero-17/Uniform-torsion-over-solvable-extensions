import AtlasSectionPresent19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Atlas Atlas.Query
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4200
theorem live_query_iff19 {K L Ω : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
    {b c : ℕ} {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective (Fin b))
    [IsClosedImmersion (prod.lift π g)]
    (y : Fin c → L) (T : Fin b → List (Formula K (Fin b ⊕ Fin c)))
    (patch : allPatchRelations π g (Equiv.refl _)
      (fun j => (T j).map (specializeGraphParameter y))) (k : Fin b) :
    Query.holds id (sectionPointQuery (T k) (.coeff 1)) (algebraMap L Ω ∘ y) ↔
      Nonempty (g ⁻¹ᵁ coordOpen k) := by
  let V := g ⁻¹ᵁ coordOpen k
  letI := (baseRing π V).toAlgebra
  let x : Fin b → Γ(X,V) := fun j => g.app _ (coordRatio j k)
  have full : Algebra.adjoin L (Set.range x) = ⊤ := all_chart_generates π g (Equiv.refl _) k
  have rel : relations x ((T k).map (specializeGraphParameter y)) := patch k
  constructor
  · intro hit
    obtain ⟨φ,hφ⟩ := sectionPointEval y (T k) (.coeff 1) x full rel hit
    by_contra he
    have hz : chartExpression x (specializeGraphParameter y (Formula.coeff (1 : K))) = 0 := by
      apply eq_zero_of_basicOpen_eq_bot
      exact bot_unique (fun p hp => (he ⟨⟨p, X.basicOpen_le _ hp⟩⟩).elim)
    exact hφ ((congrArg φ hz).trans (map_zero φ))
  · intro hv
    letI : Nonempty V := hv
    letI := sectionFinite19 x full
    refine sectionPointBack y (T k) (.coeff 1) x full rel _ rfl ?_
    simp [specializeGraphParameter,chartExpression]
#print axioms live_query_iff19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
