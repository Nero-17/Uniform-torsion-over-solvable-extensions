import Q473.Division.RestrictedLaw

/-! The closed subscheme represents a commutative group functor on all
test schemes, including nonreduced ones. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety
namespace Q473.Division

/-- The usual functor-of-points description of a commutative group scheme. -/
structure CommutativeLaw {L : Type} [Field L] (Y : Over (Spec (.of L))) where
  groupLaw : ∀ T : Over (Spec (.of L)), AddCommGroup (T ⟶ Y)
  natural : ∀ {R T : Over (Spec (.of L))} (v : R ⟶ T) (x y : T ⟶ Y),
    letI := groupLaw T
    letI := groupLaw R
    v ≫ (x+y) = (v ≫ x) + (v ≫ y)

/-- Cartier's smoothness theorem and geometric connectedness for connected
algebraic groups, restricted to proper commutative groups over number fields.
This input is independent of any immersion, ambient group or set of points. -/
def CartierConnected : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (Y : Over (Spec (.of L))),
    IsProper Y.hom → AlgebraicGeometry.IsReduced Y.left → ConnectedSpace Y.left →
      CommutativeLaw Y →
      Smooth Y.hom ∧ GeometricallyConnected Y.hom

namespace SubgroupScheme
variable {K : Type} [Field K] {F : IntermediateField K (AlgebraicClosure K)}
    {A : AbelianVariety K} {Y : Over (Spec (.of F))}
    (j : Y.left ⟶ fieldAmbient F A) (hj : j ≫ pullback.snd _ _ = Y.hom)
    [IsClosedImmersion j] (S : AddSubgroup A.Points)
    (hS : ∀ x, supportOver F A x ∈ Set.range j ↔ x ∈ S)
    [IsProper Y.hom] [AlgebraicGeometry.IsReduced (pullback Y.hom Y.hom)]

def sectionSubgroup (T : Over (Spec (.of F))) : AddSubgroup (values F A T) where
  carrier := Set.range (ambient j hj (T := T))
  zero_mem' := ambient_zero j hj S hS T
  neg_mem' := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨z,hz⟩ := ambient_zero j hj S hS T
    obtain ⟨w,hw⟩ := ambient_sub j hj S hS z x
    exact ⟨w, by rw [hw, hz, zero_sub]⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    obtain ⟨z,hz⟩ := ambient_zero j hj S hS T
    obtain ⟨w,hw⟩ := ambient_sub j hj S hS z y
    obtain ⟨u,hu⟩ := ambient_sub j hj S hS x w
    exact ⟨u, by rw [hu, hw, hz, zero_sub, sub_neg_eq_add]⟩

def sectionEquiv (T : Over (Spec (.of F))) :
    (T ⟶ Y) ≃ ↥(sectionSubgroup j hj S hS T) :=
  Equiv.ofInjective (ambient j hj) (ambient_injective j hj T)

theorem section_add (T : Over (Spec (.of F))) (x y : T ⟶ Y) :
    letI := (sectionEquiv j hj S hS T).addCommGroup
    ambient j hj (x + y) = ambient j hj x + ambient j hj y := by
  letI := (sectionEquiv j hj S hS T).addCommGroup
  exact congrArg Subtype.val ((sectionEquiv j hj S hS T).addEquiv.map_add x y)

def law : CommutativeLaw Y where
  groupLaw T := (sectionEquiv j hj S hS T).addCommGroup
  natural := by
    intro R T v x y
    letI := (sectionEquiv j hj S hS T).addCommGroup
    letI := (sectionEquiv j hj S hS R).addCommGroup
    apply ambient_injective j hj R
    rw [ambient_natural, section_add j hj S hS, map_add, section_add j hj S hS,
      ambient_natural, ambient_natural]

theorem geometric_add (x y : fieldTest F ⟶ Y) :
    letI := (law j hj S hS).groupLaw (fieldTest F)
    evaluate F A (𝟙 (fieldTest F)) (ambient j hj (x+y)) =
      evaluate F A (𝟙 (fieldTest F)) (ambient j hj x) +
      evaluate F A (𝟙 (fieldTest F)) (ambient j hj y) := by
  exact (congrArg (evaluate F A (𝟙 (fieldTest F)))
    (section_add j hj S hS (fieldTest F) x y)).trans (map_add _ _ _)

end SubgroupScheme
end Q473.Division

