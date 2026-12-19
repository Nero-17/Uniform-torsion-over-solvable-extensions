import Q473.Division.WeilModel

/-! Transport of the two Galois actions used by the Weil pairing through
the same identification of algebraic closures. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety IntermediateField

namespace Q473.Division

variable {K : Type} [Field K] [NumberField K] (H : Subgroup (Field.absoluteGaloisGroup K))

/-- The ambient algebraic closure of K is also an algebraic closure of the fixed field. -/
def weilClosure : AlgebraicClosure (fixedField H) ≃ₐ[fixedField H] AlgebraicClosure K := by
  let : IsAlgClosure (fixedField H) (AlgebraicClosure K) :=
    ⟨inferInstance, ⟨fun x => (show IsAlgebraic K x from
      Algebra.IsAlgebraic.isAlgebraic x).tower_top (fixedField H)⟩⟩
  exact IsAlgClosure.equiv (fixedField H) (AlgebraicClosure (fixedField H)) (AlgebraicClosure K)

/-- Every element of the subgroup fixes the intermediate field pointwise. -/
def weilAction (s : H) : Field.absoluteGaloisGroup (fixedField H) :=
  let σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := s.val
  let u : AlgebraicClosure K ≃ₐ[fixedField H] AlgebraicClosure K :=
    { σ.toRingEquiv with
      commutes' := fun x => (IntermediateField.mem_fixedField_iff H x.val).mp
        x.property σ s.property }
  (weilClosure H).trans (u.trans (weilClosure H).symm)

theorem weilClosure_action (s : H) (x : AlgebraicClosure (fixedField H)) :
    weilClosure H ((show AlgebraicClosure (fixedField H) ≃ₐ[fixedField H]
      AlgebraicClosure (fixedField H) from weilAction H s) x) =
      (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from s.val) (weilClosure H x) := by
  exact (weilClosure H).apply_symm_apply _

private def weilClosureSpec : fixedGeometricSpec H ≅ geometricSpec ↥(fixedField H) := by
  let e := (weilClosure H).toRingEquiv.toCommRingCatIso
  let i : Spec (.of (AlgebraicClosure K)) ≅ Spec (.of (AlgebraicClosure (fixedField H))) :=
    { hom := Spec.map e.hom
      inv := Spec.map e.inv
      hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
      inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id] }
  refine Over.isoMk i ?_
  change Spec.map (CommRingCat.ofHom (weilClosure H).toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (fixedField H) (AlgebraicClosure (fixedField H)))) =
    Spec.map (CommRingCat.ofHom (algebraMap (fixedField H) (AlgebraicClosure K)))
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact (weilClosure H).commutes

/-- The identification acts contravariantly on the test scheme for sections. -/
def weilPoints (Y : AbelianVariety (fixedField H)) :
    Y.sections (fixedGeometricSpec H) ≃+ Y.Points where
  toFun := Y.restrict (weilClosureSpec H).inv
  invFun := Y.restrict (weilClosureSpec H).hom
  left_inv x := by rw [← Y.restrict_comp, Iso.hom_inv_id, Y.restrict_id]
  right_inv x := by rw [← Y.restrict_comp, Iso.inv_hom_id, Y.restrict_id]
  map_add' := (Y.restrict (weilClosureSpec H).inv).map_add

theorem weilPoints_action (Y : AbelianVariety (fixedField H)) (s : H)
    (x : Y.sections (fixedGeometricSpec H)) :
    weilPoints H Y (Y.restrict (fixedSpecAction H s) x) =
      weilAction H s • weilPoints H Y x := by
  have he : (weilClosureSpec H).hom ≫ specAction (weilAction H s) =
      fixedSpecAction H s ≫ (weilClosureSpec H).hom := by
    let σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := s.val
    let τ : AlgebraicClosure (fixedField H) ≃ₐ[fixedField H]
      AlgebraicClosure (fixedField H) := weilAction H s
    ext1
    change Spec.map (CommRingCat.ofHom (weilClosure H).toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom τ.toAlgHom.toRingHom) =
      Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (weilClosure H).toAlgHom.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact weilClosure_action H s
  have hi : (weilClosureSpec H).inv ≫ fixedSpecAction H s =
      specAction (weilAction H s) ≫ (weilClosureSpec H).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change Y.restrict (weilClosureSpec H).inv (Y.restrict (fixedSpecAction H s) x) =
    Y.restrict (specAction (weilAction H s)) (Y.restrict (weilClosureSpec H).inv x)
  rw [← Y.restrict_comp, hi, Y.restrict_comp]

end Q473.Division
