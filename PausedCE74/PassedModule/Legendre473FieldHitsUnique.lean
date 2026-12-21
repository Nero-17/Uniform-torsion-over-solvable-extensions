import Legendre473CommonValueUnique


noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem opens_cover_of_field_hits {X : Scheme.{0}} {ι : Type}
    (U : ι → X.Opens)
    (hits : ∀ (L : Type) [Field L] (u : Spec (.of L) ⟶ X),
      ∃ i, ∃ z : Spec (.of L), u z ∈ U i) :
    (⨆ i, U i) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i, z, hz⟩ := hits _ (X.fromSpecResidueField x)
  apply TopologicalSpace.Opens.mem_iSup.mpr
  refine ⟨i, ?_⟩
  have he : (X.fromSpecResidueField x) z = x :=
    Scheme.fromSpecResidueField_apply (X := X) x z
  exact (congrArg (fun t : X => t ∈ U i) he).mp hz

theorem unique_actual_addition_of_field_hits {ι : Type}
    (U : ι → pairOpenSource.left.Opens)
    (hits : ∀ (L : Type) [Field L] (u : Spec (.of L) ⟶ pairOpenSource.left),
      ∃ i, ∃ z : Spec (.of L), u z ∈ U i)
    (charts : ∀ i, ∃ f : (U i).toScheme ⟶ fieldTarget.left,
      f ≫ fieldTarget.hom = (U i).ι ≫ pairOpenSource.hom ∧
      ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
        (p q : Option (FinitePoint L)) (a : (fieldSource L).left ⟶ (U i).toScheme),
        a ≫ (U i).ι = (prod.lift (fieldPoint p) (fieldPoint q)).left →
        a ≫ f =
          (fieldPoint ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q))).left) :
    ∃! plus : pairOpenSource ⟶ fieldTarget, ActualPairAddition plus := by
  exact unique_actual_addition_of_local_values U (opens_cover_of_field_hits U hits) charts

end Q473.Legendre473