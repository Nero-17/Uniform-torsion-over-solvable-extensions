import Q473Plus.Effect.AffineDimension
import Q473Plus.Effect.DifferentialRank
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType π]

theorem function_field_fg :
    letI := baseField π
    (⊤ : IntermediateField K X.functionField).FG := by
  letI := baseField π
  obtain ⟨_,⟨U,hU,rfl⟩,hx,-⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial) (⊤ : X.Opens).isOpen
  have : Nonempty U := ⟨⟨_,hx⟩⟩
  letI := (baseRing π U).toAlgebra
  have : Algebra.FiniteType K Γ(X,U) := by
    apply RingHom.finiteType_algebraMap.mp
    exact (π.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
      (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (.of K)).inv.hom
        (ConcreteCategory.bijective_of_isIso _).2)
  have : IsFractionRing Γ(X,U) X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  have : IsScalarTower K Γ(X,U) X.functionField :=
    IsScalarTower.of_algebraMap_eq (fun r => (base_germ π U r).symm)
  have : Algebra.EssFiniteType Γ(X,U) X.functionField :=
    .of_isLocalization _ (nonZeroDivisors Γ(X,U))
  exact IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.comp K Γ(X,U) X.functionField)

theorem function_field_trdeg [CharZero K] :
    letI := baseField π
    Algebra.trdeg K X.functionField =
      Module.finrank X.functionField (KaehlerDifferential K X.functionField) := by
  letI := baseField π
  obtain ⟨n,_,ht⟩ := function_field_dimension π
  exact ht.trans (congrArg _ (differential_rank_of_trdeg ht))
end Q473Plus.Effect.Payload
