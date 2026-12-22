import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
variable {X B : Scheme.{0}} [IsIntegral X] [IsIntegral B]
    (π : X ⟶ B) [IsDominant π] [LocallyOfFinitePresentation π]
    {K : Type} [Field K] [CharZero K] (t : B ⟶ Spec (CommRingCat.of K))
include t
set_option backward.isDefEq.respectTransparency false in
theorem genericRelativeSmooth : genericPoint X ∈ π.smoothLocus := by
  have hg : π (genericPoint X) = genericPoint B := by
    apply ((genericPoint_spec B).eq _).symm
    convert (genericPoint_spec X).image π.continuous
    rw [Set.image_univ,π.denseRange.closure_range]
  have field : IsField (B.presheaf.stalk (π (genericPoint X))) := by
    rw [hg]
    exact Field.toIsField B.functionField
  let _ : Field (B.presheaf.stalk (π (genericPoint X))) := field.toField
  let u : K →+* B.presheaf.stalk (π (genericPoint X)) :=
    (t.stalkMap (π (genericPoint X))).hom.comp
      (algebraMap K ((Spec.structureSheaf K).presheaf.stalk (t (π (genericPoint X)))))
  have : CharZero (B.presheaf.stalk (π (genericPoint X))) :=
    charZero_of_injective_ringHom u.injective
  have := LocallyOfFiniteType.stalkMap π (genericPoint X)
  rw [Scheme.Hom.mem_smoothLocus]
  algebraize [(π.stalkMap (genericPoint X)).hom]
  exact Algebra.FormallySmooth.of_perfectField

theorem denseRelativeSmooth : Dense (π.smoothLocus : Set X) :=
  π.smoothLocus.isOpen.dense ⟨_, genericRelativeSmooth π t⟩

theorem denseSmoothRestriction : Dense (π.smoothLocus : Set X) ∧
    Smooth (π.smoothLocus.ι ≫ π) := by
  refine ⟨denseRelativeSmooth π t, ?_⟩
  rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
  exact top_unique (fun x _ => x.property)
#print axioms denseSmoothRestriction
end Q473Plus.Effect.Payload.GeometricFamily
