import Legendre473ObjectGeometry
import Legendre473ProperActual

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem legendre_pair_reduced : IsReduced (legendreObject ⨯ legendreObject).left := by
  haveI : GeometricallyReduced legendreObject.hom := legendreObject_geometry.2.1
  haveI : Smooth legendreObject.hom := legendreObject_geometry.2.2
  haveI : IsReduced legendreObject.left :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian legendreObject.hom
  haveI : IsLocallyNoetherian legendreObject.left :=
    LocallyOfFiniteType.isLocallyNoetherian legendreObject.hom
  exact isReduced_of_isOpenImmersion (Over.prodLeftIsoPullback legendreObject legendreObject).hom

set_option backward.isDefEq.respectTransparency false in
theorem legendre_add_glue_on_fields
    (U : (legendreObject ⨯ legendreObject).left.OpenCover)
    (f : ∀ i, U.X i ⟶ legendreObject.left)
    (base : ∀ i, f i ≫ legendreObject.hom = U.f i ≫ (legendreObject ⨯ legendreObject).hom)
    (agree : ∀ i j (L : Type) [Field L] (u : Spec (.of L) ⟶ pullback (U.f i) (U.f j)),
      u ≫ pullback.fst (U.f i) (U.f j) ≫ f i = u ≫ pullback.snd (U.f i) (U.f j) ≫ f j) :
    ∃ m : (legendreObject ⨯ legendreObject) ⟶ legendreObject, ∀ i, U.f i ≫ m.left = f i := by
  haveI : IsProper legendreObject.hom := legendreToBase_proper
  haveI := legendre_pair_reduced
  have compat : ∀ i j, pullback.fst (U.f i) (U.f j) ≫ f i =
      pullback.snd (U.f i) (U.f j) ≫ f j := by
    intro i j
    haveI : IsReduced (U.X i) := isReduced_of_isOpenImmersion (U.f i)
    haveI : IsReduced (pullback (U.f i) (U.f j)) :=
      isReduced_of_isOpenImmersion (pullback.fst (U.f i) (U.f j))
    refine ext_of_fromSpecResidueField_eq _ _ legendreObject.hom Set.univ dense_univ ?_ ?_
    · intro x _
      exact agree i j _ ((pullback (U.f i) (U.f j)).fromSpecResidueField x)
    · rw [Category.assoc, Category.assoc, base, base, ← Category.assoc,
        pullback.condition, Category.assoc]
  let g := U.glueMorphisms f compat
  have hg (i) : U.f i ≫ g = f i := U.ι_glueMorphisms f compat i
  have hb : g ≫ legendreObject.hom = (legendreObject ⨯ legendreObject).hom := by
    apply U.hom_ext
    intro i
    rw [← Category.assoc, hg, base]
  exact ⟨Over.homMk g hb, hg⟩

end Q473.Legendre473
