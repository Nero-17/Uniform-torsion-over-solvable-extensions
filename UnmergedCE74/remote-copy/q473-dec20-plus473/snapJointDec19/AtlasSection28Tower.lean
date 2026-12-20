import AtlasSection28Inverse
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
theorem sectionPrincipalTower28 {L : Type} [Field L]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L))
    {V : X.Opens} (aff : IsAffineOpen V) (s : Γ(X,V))
    [Nonempty (X.basicOpen s)] :
    letI := (baseRing π V).toAlgebra
    letI := (baseRing π (X.basicOpen s)).toAlgebra
    IsScalarTower L Γ(X,V) Γ(X,X.basicOpen s) := by
  let U := X.basicOpen s
  letI := baseField π
  letI := (baseRing π V).toAlgebra
  letI := (baseRing π U).toAlgebra
  have hp : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
      (by simpa using (show Nonempty U from inferInstance))
  let a := homOfLE (X.basicOpen_le s)
  letI : Nonempty V := ⟨⟨_, X.basicOpen_le s hp⟩⟩
  letI : IsFractionRing Γ(X,U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U (aff.basicOpen s)
  apply IsScalarTower.of_algebraMap_eq
  intro r
  apply IsFractionRing.injective Γ(X,U) X.functionField
  exact (base_germ π U r).trans
    ((base_germ π V r).symm.trans
      (ConcreteCategory.congr_hom (X.presheaf.germ_res a (genericPoint X) hp)
        (baseRing π V r)).symm)
#print axioms sectionPrincipalTower28
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
