import AtlasSectionPrincipalParameters19
import AtlasSectionFourCharts19
import AtlasSectionReverse
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query MvPolynomial
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
theorem sectionExpress_unique19 {L : Type} [Field L] {b : ℕ}
    {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective (Fin b))
    [IsClosedImmersion (prod.lift π g)]
    (E : Fin b → List (Formula L (Fin b)))
    (patch : allPatchRelations π g (Equiv.refl _) E)
    (i : live g) (w : Γ(X,projectiveOpen g i)) :
    letI := (baseRing π (projectiveOpen g i)).toAlgebra
    let x := fun j => allRatio g j i
    ∃ W : Formula L (Fin b), chartExpression x W = w ∧
      ∀ P : Formula L (Fin b), chartExpression x P = w →
        P.poly id - W.poly id ∈ Ideal.span ((fun p : Formula L (Fin b) => p.poly id) ''
            {p | p ∈ E i.val}) := by
  letI := (baseRing π (projectiveOpen g i)).toAlgebra
  let x := fun j => allRatio g j i
  have rel : relations x (E i.val) := patch i.val
  obtain ⟨W,hW⟩ := sectionExpress19 π g i w
  refine ⟨W,hW,?_⟩
  intro P hP
  unfold relations at rel
  rw [← rel]
  apply RingHom.mem_ker.mpr
  change aeval x (P.poly id - W.poly id) = 0
  rw [map_sub,expression_aeval,expression_aeval,hP,hW,sub_self]
theorem chartExpression_zero_of_mem_span19
    {L S : Type} [Field L] [Field S] [Algebra L S] {m : ℕ}
    (x : Fin m → S) (E : List (Formula L (Fin m)))
    (hx : ∀ p ∈ E, chartExpression x p = 0)
    (F : Formula L (Fin m))
    (hF : F.poly id ∈ Ideal.span
      ((fun p : Formula L (Fin m) => p.poly id) '' {p | p ∈ E})) :
    chartExpression x F = 0 := by
  have hle : Ideal.span
      ((fun p : Formula L (Fin m) => p.poly id) '' {p | p ∈ E}) ≤
      RingHom.ker (aeval (R := L) x).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨p, hp, rfl⟩
    exact RingHom.mem_ker.mpr ((expression_aeval x p).trans (hx p hp))
  exact (expression_aeval x F).symm.trans (RingHom.mem_ker.mp (hle hF))
theorem sectionFinite19 {L R : Type} [Field L] [CommRing R] [Algebra L R] {b : ℕ}
    (x : Fin b → R) (full : Algebra.adjoin L (Set.range x) = ⊤) : Algebra.FiniteType L R := by
  classical
  refine ⟨⟨Finset.univ.image x, ?_⟩⟩
  simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using full
#print axioms sectionExpress_unique19
#print axioms chartExpression_zero_of_mem_span19
#print axioms sectionFinite19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
