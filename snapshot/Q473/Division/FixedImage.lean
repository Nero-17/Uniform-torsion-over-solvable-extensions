import Q473.Division.FieldOrbit
import Q473.Division.DescentImage
import Q473.Division.FixedFields
import Q473.Variety.ClosureChange

/-! The closed image over an intermediate field, evaluated over the
original algebraic closure. The field extension may be infinite. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety IntermediateField

namespace Q473.Division

variable {K : Type} [Field K] (F : IntermediateField K (AlgebraicClosure K))

abbrev fieldTest : Over (Spec (.of F)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure K))))

theorem fieldTest_over : (fieldTest F).hom ≫ baseSpecMap F = (geometricSpec K).hom := by
  change Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure K))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K F)) =
    Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (IsScalarTower.algebraMap_apply K F (AlgebraicClosure K) x).symm

theorem fieldTest_integral : IsIntegralHom (fieldTest F).hom := by
  apply IsIntegralHom.SpecMap_iff.mpr
  intro x
  exact ((show IsAlgebraic K x from Algebra.IsAlgebraic.isAlgebraic x).tower_top F).isIntegral

variable (A : AbelianVariety K)

abbrev fieldAmbient := pullback A.obj.hom (baseSpecMap F)

def pointOver (x : A.Points) :
    Spec (.of (AlgebraicClosure K)) ⟶ fieldAmbient F A :=
  pullback.lift (show geometricSpec K ⟶ A.obj from x).left (fieldTest F).hom
    ((show geometricSpec K ⟶ A.obj from x).w.trans (fieldTest_over F).symm)

def supportOver (x : A.Points) : fieldAmbient F A :=
  pointOver F A x (IsLocalRing.closedPoint (AlgebraicClosure K))

theorem pointOver_fst (x : A.Points) :
    pointOver F A x ≫ pullback.fst A.obj.hom (baseSpecMap F) =
      (show geometricSpec K ⟶ A.obj from x).left := pullback.lift_fst _ _ _

theorem pointOver_snd (x : A.Points) :
    pointOver F A x ≫ pullback.snd A.obj.hom (baseSpecMap F) =
      (fieldTest F).hom := pullback.lift_snd _ _ _

variable {F A}

theorem same_support_conjugate {x y : A.Points}
    (h : supportOver F A x = supportOver F A y) :
    ∃ s : Field.absoluteGaloisGroup K, s ∈ F.fixingSubgroup ∧ s • x = y := by
  letI : IsAlgClosure F (AlgebraicClosure K) :=
    ⟨inferInstance, ⟨fun a => (show IsAlgebraic K a from
      Algebra.IsAlgebraic.isAlgebraic a).tower_top F⟩⟩
  obtain ⟨s, hs⟩ := same_point_conjugate (F := F) (L := AlgebraicClosure K)
    (pullback.snd A.obj.hom (baseSpecMap F)) (pointOver F A x) (pointOver F A y)
    (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) h
  let t : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := s.restrictScalars K
  refine ⟨t, (mem_fixingSubgroup_iff F t).mpr (fun a ha => s.commutes ⟨a, ha⟩), ?_⟩
  change (show geometricSpec K ⟶ A.obj from (show Field.absoluteGaloisGroup K from t) • x) =
    (show geometricSpec K ⟶ A.obj from y)
  ext1
  have h' := congrArg (fun a => a ≫ pullback.fst A.obj.hom (baseSpecMap F)) hs
  rw [Category.assoc, pointOver_fst, pointOver_fst] at h'
  exact h'

variable {B : AbelianVariety (AlgebraicClosure K)}
    {u : B.obj.left ⟶ fieldAmbient F A}

theorem field_image_closed_connected
    (hu : u ≫ pullback.snd _ _ = B.obj.hom ≫ (fieldTest F).hom) :
    IsClosed (Set.range u) ∧ _root_.IsConnected (Set.range u) := by
  letI : IsProper A.obj.hom := A.proper
  letI : IsProper B.obj.hom := B.proper
  letI : IsIntegralHom (fieldTest F).hom := fieldTest_integral F
  letI : GeometricallyConnected B.obj.hom := B.connected
  letI : ConnectedSpace B.obj.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton B.obj.hom
  have : UniversallyClosed (u ≫ pullback.snd A.obj.hom (baseSpecMap F)) := by
    rw [hu]
    infer_instance
  have : UniversallyClosed u :=
    UniversallyClosed.of_comp_of_isSeparated u (pullback.snd A.obj.hom (baseSpecMap F))
  exact ⟨u.isClosedMap.isClosed_range, isConnected_range u.continuous⟩

/-- A closed point in the image has a geometric preimage in the source. -/
theorem exists_closed_preimage {y : A.Points} (hy : supportOver F A y ∈ Set.range u) :
    ∃ x : B.sections (CMBasePoint (AlgebraicClosure K)),
      u ((show CMBasePoint _ ⟶ B.obj from x).left
        (IsLocalRing.closedPoint (AlgebraicClosure K))) = supportOver F A y := by
  letI : IsProper B.obj.hom := B.proper
  letI : IsProper A.obj.hom := A.proper
  letI : JacobsonSpace B.obj.left := LocallyOfFiniteType.jacobsonSpace B.obj.hom
  letI : IsIntegralHom (fieldTest F).hom := fieldTest_integral F
  have : UniversallyClosed (pointOver F A y ≫ pullback.snd A.obj.hom (baseSpecMap F)) := by
    rw [pointOver_snd]
    infer_instance
  have : UniversallyClosed (pointOver F A y) :=
    UniversallyClosed.of_comp_of_isSeparated _ (pullback.snd A.obj.hom (baseSpecMap F))
  have hclosed : IsClosed {supportOver F A y} := by
    have h := (pointOver F A y).isClosedMap.isClosed_range
    have hr : Set.range (pointOver F A y) = {supportOver F A y} := by
      apply Set.range_eq_singleton
      exact fun a => congrArg (pointOver F A y)
        (Subsingleton.elim a (IsLocalRing.closedPoint (AlgebraicClosure K)))
    exact hr ▸ h
  obtain ⟨z, hz⟩ := hy
  have hne : (u ⁻¹' {supportOver F A y}).Nonempty := ⟨z, hz⟩
  obtain ⟨w, hw, hc⟩ := nonempty_inter_closedPoints hne
    (hclosed.preimage u.continuous).isLocallyClosed
  refine ⟨Over.homMk (pointOfClosedPoint B.obj.hom w hc)
    (pointOfClosedPoint_comp B.obj.hom w hc), ?_⟩
  change u (pointOfClosedPoint B.obj.hom w hc _) = _
  exact (congrArg u (pointOfClosedPoint_apply B.obj.hom w hc
    (IsLocalRing.closedPoint (AlgebraicClosure K)))).trans hw

end Q473.Division

