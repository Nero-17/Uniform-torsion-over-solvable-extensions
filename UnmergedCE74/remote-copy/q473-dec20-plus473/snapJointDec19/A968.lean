import AtlasSourceGenericGI

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry

/-- Transfer the hypersurface open along the certified isomorphism,
then extend across the omitted locus of the reduced fibre. -/
theorem geometricFibreOfHypersurfaceOpen
    {H U X : Scheme.{0}} [IsReduced X]
    {K : Type} [Field K]
    (p : X ⟶ Spec (CommRingCat.of K))
    (i : U ⟶ X) [QuasiCompact i] [IsDominant i]
    (e : H ≅ U) (q : H ⟶ Spec (CommRingCat.of K))
    [GeometricallyIntegral q] (hcomm : e.hom ≫ i ≫ p = q) :
    GeometricallyIntegral p := by
  haveI : GeometricallyIntegral ((e.hom ≫ i) ≫ p) := by
    rw [Category.assoc, hcomm]
    infer_instance
  exact Q473Plus.Dominance.geometricallyIntegral_of_dense (e.hom ≫ i) p

#print axioms geometricFibreOfHypersurfaceOpen
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

