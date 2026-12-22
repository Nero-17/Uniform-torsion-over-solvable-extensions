import Q473Plus.Effect.IntegralChart
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
variable {I : Type} [Fintype I]

theorem projective_proper {X : Scheme.{0}} {K : Type} [Field K]
    (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    [IsClosedImmersion (prod.lift π g)] : IsProper π := by
  have ft : Algebra.FiniteType (grading I 0) (MvPolynomial I ℤ) := by
    classical
    refine ⟨Finset.univ.image MvPolynomial.X, ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    apply top_unique
    intro p hp
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => exact Subalgebra.algebraMap_mem _ (⟨MvPolynomial.C a,MvPolynomial.isHomogeneous_C _ a⟩ : grading I 0)
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))
  let f := CommRingCat.ofHom (Int.castRingHom (grading I 0))
  have cl : IsClosedImmersion (Spec.map f) :=
    IsClosedImmersion.spec_of_surjective f (fun a => degree_zero_int a)
  have pr : IsProper (specZIsTerminal.from (projective I)) := by
    rw [specZIsTerminal.hom_ext (specZIsTerminal.from (projective I))
      (Proj.toSpecZero (grading I) ≫ Spec.map f)]
    infer_instance
  have fst : IsProper (prod.fst : Spec (CommRingCat.of K) ⨯ projective I ⟶ _) :=
    MorphismProperty.of_isPullback (P := @IsProper)
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (prodIsProd (Spec (CommRingCat.of K)) (projective I)) specZIsTerminal).flip pr
  exact (prod.lift_fst π g) ▸ (inferInstance : IsProper (prod.lift π g ≫ prod.fst))

end Q473Plus.Effect.Payload
