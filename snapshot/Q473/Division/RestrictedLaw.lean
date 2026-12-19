import Q473.Division.ClosedPointTest

/-! Restriction of a commutative group law to a closed subscheme.
The geometric point condition is used only on the base and the self-product. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety
namespace Q473.Division.SubgroupScheme

variable {K : Type} [Field K] {F : IntermediateField K (AlgebraicClosure K)}
    {A : AbelianVariety K} {Y : Over (Spec (.of F))}
    (j : Y.left ⟶ fieldAmbient F A) (hj : j ≫ pullback.snd _ _ = Y.hom)

/-- The underlying ambient section, with the test scheme viewed over K. -/
def ambient {T : Over (Spec (.of F))} (x : T ⟶ Y) : values F A T :=
  Over.homMk (x.left ≫ j ≫ pullback.fst A.obj.hom (baseSpecMap F)) (by
    change _ = T.hom ≫ baseSpecMap F
    rw [Category.assoc, Category.assoc j, pullback.condition, ← Category.assoc j, hj,
      ← Category.assoc, x.w])

theorem ambient_natural {R T : Over (Spec (.of F))} (v : R ⟶ T) (x : T ⟶ Y) :
    ambient j hj (v ≫ x) =
      A.restrict ((Over.map (baseSpecMap F)).map v) (ambient j hj x) := by
  change (show (Over.map (baseSpecMap F)).obj R ⟶ A.obj from _) =
    (show (Over.map (baseSpecMap F)).obj R ⟶ A.obj from _)
  ext1
  exact Category.assoc v.left x.left _

theorem overSection_ambient {T : Over (Spec (.of F))} (x : T ⟶ Y) :
    overSection F A (ambient j hj x) = x.left ≫ j := by
  apply pullback.hom_ext
  · rw [overSection, pullback.lift_fst, Category.assoc]
    rfl
  · rw [overSection, pullback.lift_snd, Category.assoc, hj, x.w]

theorem ambient_injective [IsClosedImmersion j] (T : Over (Spec (.of F))) :
    Function.Injective (ambient j hj (T := T)) := by
  intro x y h
  ext1
  apply (cancel_mono j).mp
  rw [← overSection_ambient j hj, ← overSection_ambient j hj, h]

theorem eval_ambient {T : Over (Spec (.of F))} (x : T ⟶ Y) (t : fieldTest F ⟶ T) :
    pointOver F A (evaluate F A t (ambient j hj x)) = t.left ≫ x.left ≫ j := by
  rw [overSection_eval, overSection_ambient]

variable [IsClosedImmersion j] (S : AddSubgroup A.Points)
    (hS : ∀ x, supportOver F A x ∈ Set.range j ↔ x ∈ S)

include hS in
theorem ambient_mem {T : Over (Spec (.of F))} (x : T ⟶ Y) (t : fieldTest F ⟶ T) :
    evaluate F A t (ambient j hj x) ∈ S := by
  rw [← hS, supportOver, eval_ambient]
  exact ⟨_, rfl⟩

include hS in
theorem ambient_lift {T : Over (Spec (.of F))} [LocallyOfFiniteType T.hom]
    [AlgebraicGeometry.IsReduced T.left] (u : values F A T)
    (h : ∀ t : fieldTest F ⟶ T, evaluate F A t u ∈ S) :
    ∃ x : T ⟶ Y, ambient j hj x = u := by
  obtain ⟨x, hx⟩ := overSection_lift j hj u (fun t => (hS _).mpr (h t))
  refine ⟨x, ?_⟩
  change (show (Over.map (baseSpecMap F)).obj T ⟶ A.obj from _) =
    (show (Over.map (baseSpecMap F)).obj T ⟶ A.obj from u)
  ext1
  have e := congrArg (fun a => a ≫ pullback.fst A.obj.hom (baseSpecMap F)) hx
  rw [Category.assoc, overSection, pullback.lift_fst] at e
  exact e

include hS in
theorem ambient_zero (T : Over (Spec (.of F))) : ∃ x : T ⟶ Y, ambient j hj x = 0 := by
  let B := Over.mk (𝟙 (Spec (.of F)))
  let v : T ⟶ B := Over.homMk T.hom (Category.comp_id _)
  letI : LocallyOfFiniteType B.hom := by change LocallyOfFiniteType (𝟙 _); infer_instance
  letI : AlgebraicGeometry.IsReduced B.left := by
    change AlgebraicGeometry.IsReduced (Spec (.of F))
    infer_instance
  obtain ⟨z, hz⟩ := ambient_lift j hj S hS (0 : values F A B)
    (fun t => by rw [map_zero]; exact S.zero_mem)
  exact ⟨v ≫ z, by rw [ambient_natural, hz, map_zero]⟩

variable [IsProper Y.hom] [AlgebraicGeometry.IsReduced (pullback Y.hom Y.hom)]

include hS in
theorem ambient_sub {T : Over (Spec (.of F))} (x y : T ⟶ Y) :
    ∃ z : T ⟶ Y, ambient j hj z = ambient j hj x - ambient j hj y := by
  let P := Over.mk (pullback.fst Y.hom Y.hom ≫ Y.hom)
  let p : P ⟶ Y := Over.homMk (pullback.fst _ _) rfl
  let q : P ⟶ Y := Over.homMk (pullback.snd _ _) pullback.condition.symm
  letI : LocallyOfFiniteType P.hom := by
    change LocallyOfFiniteType (pullback.fst Y.hom Y.hom ≫ Y.hom)
    infer_instance
  letI : AlgebraicGeometry.IsReduced P.left := by
    change AlgebraicGeometry.IsReduced (pullback Y.hom Y.hom)
    infer_instance
  obtain ⟨z, hz⟩ := ambient_lift j hj S hS (ambient j hj p - ambient j hj q)
    (fun t => by
      rw [map_sub]
      exact S.sub_mem (ambient_mem j hj S hS p t) (ambient_mem j hj S hS q t))
  let v : T ⟶ P := Over.homMk (pullback.lift x.left y.left (x.w.trans y.w.symm))
    (by change _ ≫ pullback.fst Y.hom Y.hom ≫ Y.hom = _; rw [pullback.lift_fst_assoc, x.w])
  have hp : v ≫ p = x := by ext1; exact pullback.lift_fst _ _ _
  have hq : v ≫ q = y := by ext1; exact pullback.lift_snd _ _ _
  exact ⟨v ≫ z, by
    rw [ambient_natural, hz, map_sub, ← ambient_natural, ← ambient_natural, hp, hq]⟩

end Q473.Division.SubgroupScheme

