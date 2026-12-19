import Q473.Division.ClosedSubgroup

/-! Detection of a closed subset on geometric points after a field extension. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety
namespace Q473.Division

variable {K : Type} [Field K] {F : IntermediateField K (AlgebraicClosure K)}

/-- Test a closed condition after pulling back to the algebraic closure.
Only the pullback needs to have enough closed rational points. -/
theorem closed_test_over (T : Over (Spec (.of F))) [LocallyOfFiniteType T.hom]
    (Z : Set T.left) (hZ : IsClosed Z)
    (h : ∀ t : fieldTest F ⟶ T, t.left (IsLocalRing.closedPoint (AlgebraicClosure K)) ∈ Z) :
    ∀ x : T.left, x ∈ Z := by
  let a := pullback.fst T.hom (fieldTest F).hom
  let b : pullback T.hom (fieldTest F).hom ⟶ Spec (.of (AlgebraicClosure K)) :=
    pullback.snd T.hom (fieldTest F).hom
  let : LocallyOfFiniteType b := by unfold b; infer_instance
  let : JacobsonSpace ↥(pullback T.hom (fieldTest F).hom) :=
    LocallyOfFiniteType.jacobsonSpace b
  intro x
  by_contra hx
  have hx' : x ∈ Set.range a := by
    rw [show a = pullback.fst T.hom (fieldTest F).hom from rfl,
      Scheme.Pullback.range_fst]
    exact ⟨IsLocalRing.closedPoint (AlgebraicClosure K), Subsingleton.elim _ _⟩
  obtain ⟨y, hy⟩ := hx'
  have hne : (a ⁻¹' Zᶜ).Nonempty := ⟨y, show a y ∉ Z by rw [hy]; exact hx⟩
  obtain ⟨z, hz, hc⟩ := nonempty_inter_closedPoints hne
    (hZ.isOpen_compl.preimage a.continuous).isLocallyClosed
  let p := pointOfClosedPoint b z hc
  have hp : p ≫ b = 𝟙 _ := pointOfClosedPoint_comp b z hc
  have ha : a ≫ T.hom = b ≫ (fieldTest F).hom := pullback.condition
  let t : fieldTest F ⟶ T := Over.homMk (p ≫ a) (by
    rw [Category.assoc, ha, ← Category.assoc, hp]
    exact Category.id_comp (fieldTest F).hom)
  have ht : a (p (IsLocalRing.closedPoint (AlgebraicClosure K))) ∈ Z := h t
  have hpz : p (IsLocalRing.closedPoint (AlgebraicClosure K)) = z :=
    pointOfClosedPoint_apply b z hc _
  rw [hpz] at ht
  exact hz ht

namespace SubgroupScheme

variable (F) (A : AbelianVariety K)

/-- On the original geometric point the two structural maps coincide. -/
def toFieldTest : geometricSpec K ⟶ (Over.map (baseSpecMap F)).obj (fieldTest F) :=
  Over.homMk (𝟙 _) ((Category.id_comp _).trans (fieldTest_over F))

abbrev values (T : Over (Spec (.of F))) :=
  A.sections ((Over.map (baseSpecMap F)).obj T)

def evaluate {T : Over (Spec (.of F))} (t : fieldTest F ⟶ T) :
    values F A T →+ A.Points :=
  (A.restrict (toFieldTest F)).comp (A.restrict ((Over.map (baseSpecMap F)).map t))

def overSection {T : Over (Spec (.of F))} (u : values F A T) :
    T.left ⟶ fieldAmbient F A :=
  pullback.lift (show (Over.map (baseSpecMap F)).obj T ⟶ A.obj from u).left T.hom
    (show (Over.map (baseSpecMap F)).obj T ⟶ A.obj from u).w

theorem overSection_eval {T : Over (Spec (.of F))} (u : values F A T)
    (t : fieldTest F ⟶ T) :
    pointOver F A (evaluate F A t u) = t.left ≫ overSection F A u := by
  apply pullback.hom_ext
  · rw [pointOver_fst, Category.assoc, overSection, pullback.lift_fst]
    exact Category.id_comp _
  · rw [pointOver_snd, Category.assoc, overSection, pullback.lift_snd, t.w]

variable {F A} {Y : Over (Spec (.of F))} (j : Y.left ⟶ fieldAmbient F A)
    (hj : j ≫ pullback.snd _ _ = Y.hom)

include hj in
theorem overSection_lift {T : Over (Spec (.of F))} [LocallyOfFiniteType T.hom]
    [AlgebraicGeometry.IsReduced T.left] [IsClosedImmersion j] (u : values F A T)
    (h : ∀ t : fieldTest F ⟶ T, supportOver F A (evaluate F A t u) ∈ Set.range j) :
    ∃ z : T ⟶ Y, z.left ≫ j = overSection F A u := by
  have hm := closed_test_over T (overSection F A u ⁻¹' Set.range j)
    (j.isClosedMap.isClosed_range.preimage (overSection F A u).continuous)
    (fun t => by
      have ht := h t
      rw [supportOver, overSection_eval] at ht
      exact ht)
  obtain ⟨v, hv⟩ := Q473.CountBridge.lift_through_closed j (overSection F A u)
    (by rintro _ ⟨x,rfl⟩; exact hm x)
  refine ⟨Over.homMk v ?_, hv⟩
  rw [← hj, ← Category.assoc, hv, overSection, pullback.lift_snd]

end SubgroupScheme
end Q473.Division

