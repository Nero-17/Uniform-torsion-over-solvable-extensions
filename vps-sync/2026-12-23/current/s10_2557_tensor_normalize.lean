import s10_2557_tensor_line

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules Q473.CE74.TensorLine
open scoped TensorProduct
namespace Q473.CE74.TensorNormalize
noncomputable section
universe u
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}}

abbrev O (B : Scheme.{u}) : B.Modules := SheafOfModules.unit B.ringCatSheaf

def rawUnit (B : Scheme.{u}) : raw (O B) (O B) ≅ (O B).val :=
  MonoidalCategory.leftUnitor (C := PresheafOfModulesOfCommRing.{u} B.presheaf)
    (O B).val

abbrev adj (B : Scheme.{u}) :=
  PresheafOfModules.sheafificationAdjunction.{u} (R := B.ringCatSheaf)
    (𝟙 B.ringCatSheaf.obj)

def e (B : Scheme.{u}) : O B ⟶ line (O B) (O B) :=
  ⟨(rawUnit B).inv ≫ (adj B).unit.app (raw (O B) (O B))⟩

theorem e_section (B : Scheme.{u}) (U : B.Opens) (r : Γ(B,U)) :
    (e B).app U r = pure (O B) (O B) U (1 : Γ(B,U)) r := rfl

def multiply (B : Scheme.{u}) : line (O B) (O B) ⟶ O B :=
  ((adj B).homEquiv (raw (O B) (O B)) (O B)).symm (rawUnit B).hom

theorem e_multiply (B : Scheme.{u}) : e B ≫ multiply B = 𝟙 (O B) := by
  have h := ((adj B).homEquiv (raw (O B) (O B)) (O B)).apply_symm_apply
    (rawUnit B).hom
  rw [Adjunction.homEquiv_unit] at h
  apply SheafOfModules.hom_ext
  change ((rawUnit B).inv ≫ (adj B).unit.app (raw (O B) (O B))) ≫
    (SheafOfModules.forget B.ringCatSheaf ⋙ PresheafOfModules.restrictScalars
      (𝟙 B.ringCatSheaf.obj)).map (multiply B) = 𝟙 _
  rw [Category.assoc]
  exact (congrArg (fun a => (rawUnit B).inv ≫ a) h).trans (rawUnit B).inv_hom_id

def tensorMap {M N P Q : X.Modules} (s : M ⟶ P) (t : N ⟶ Q) :
    line M N ⟶ line P Q :=
  (PresheafOfModules.sheafification (R := X.ringCatSheaf)
    (𝟙 X.ringCatSheaf.obj)).map
    (PresheafOfModulesOfCommRing.Monoidal.tensorHom (R := X.presheaf) s.val t.val)

theorem tensorMap_pure {M N P Q : X.Modules} (s : M ⟶ P) (t : N ⟶ Q)
    (U : X.Opens) (x : Γ(M,U)) (y : Γ(N,U)) :
    (tensorMap s t).app U (pure M N U x y) =
      pure P Q U (s.app U x) (t.app U y) := by
  have h := (adj X).unit.naturality
    (PresheafOfModulesOfCommRing.Monoidal.tensorHom (R := X.presheaf) s.val t.val)
  exact (congrArg (fun a => (PresheafOfModules.Hom.app a (op U))
    (x ⊗ₜ[Γ(X,U)] y)) h).symm

private theorem finalOpens (f : X ⟶ Y) : (Opens.map f.base).Final where
  out U := by
    let t : StructuredArrow U (Opens.map f.base) :=
      StructuredArrow.mk (Y := (⊤ : Y.Opens)) (homOfLE (show U ≤ ⊤ from le_top))
    apply isConnected_of_isTerminal _ (x := t)
    refine Limits.IsTerminal.ofUniqueHom (fun s =>
      StructuredArrow.homMk (homOfLE (show s.right ≤ ⊤ from le_top))
        (by apply Subsingleton.elim)) ?_
    intro s g
    ext <;> apply Subsingleton.elim

private theorem unitGeneral {C D : Type u} [Category.{u} C] [Category.{u} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
    {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
    [Functor.IsContinuous F J K] [F.Final]
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
    [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint] :
    IsIso (SheafOfModules.pullbackObjUnitToUnit φ) := by infer_instance

local instance rightAdj (f : X ⟶ Y) : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint := (pullbackPushforwardAdjunction f).isRightAdjoint
theorem unitIsIso (f : X ⟶ Y) :
    IsIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) := by
  letI : (Opens.map f.base).Final := finalOpens f
  exact unitGeneral.{u} (F := Opens.map f.base) (S := Y.ringCatSheaf)
    (R := X.ringCatSheaf) f.toRingCatSheafHom

def unitIso (f : X ⟶ Y) :
    (pullback f).obj (O Y) ≅ O X := by
  exact @asIso _ _ _ _ (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) (unitIsIso f)

variable (f : X ⟶ Y)

abbrev unitArrow : O Y ⟶ (pushforward f).obj (O X) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

abbrev P := (pullback f).obj (O Y)

def eta : O Y ⟶ (pushforward f).obj (P f) :=
  (pullbackPushforwardAdjunction f).unit.app (O Y)

def pulledOne (U : Y.Opens) : Γ(P f, f ⁻¹ᵁ U) :=
  (eta f).app U (1 : Γ(Y,U))

theorem pulledOne_res {U V : Y.Opens} (h : V ≤ U) :
    (P f).presheaf.map ((Opens.map f.base).map (homOfLE h)).op (pulledOne f U) =
      pulledOne f V := by
  have hn := (ConcreteCategory.congr_hom
    ((eta f).mapPresheaf.naturality (homOfLE h).op) (1 : Γ(Y,U))).symm
  change (P f).presheaf.map ((Opens.map f.base).map (homOfLE h)).op (pulledOne f U) =
    (eta f).app V (Y.presheaf.map (homOfLE h).op (1 : Γ(Y,U))) at hn
  rw [map_one] at hn
  exact hn

abbrev target := line (P f) (P f)

def pairSection : SheafOfModules.sections ((pushforward f).obj (target f)) :=
  PresheafOfModules.sectionsMk
    (M := ((pushforward f).obj (target f)).val)
    (fun U => pure (P f) (P f) (f ⁻¹ᵁ U.unop)
      (pulledOne f U.unop) (pulledOne f U.unop)) (by
      intro U V g
      change (target f).presheaf.map ((Opens.map f.base).map g.unop).op
        (pure (P f) (P f) _ (pulledOne f U.unop) (pulledOne f U.unop)) = _
      have h := ((Opens.map f.base).map g.unop).le
      change (line (P f) (P f)).presheaf.map (homOfLE h).op
        (pure (P f) (P f) _ (pulledOne f U.unop) (pulledOne f U.unop)) = _
      rw [pure_res]
      exact congrArg₂ (pure (P f) (P f) _) (pulledOne_res f g.unop.le)
        (pulledOne_res f g.unop.le))

def pairArrow : O Y ⟶ (pushforward f).obj (target f) :=
  (SheafOfModules.unitHomEquiv ((pushforward f).obj (target f))).symm (pairSection f)

def comparison : (pullback f).obj (line (O Y) (O Y)) ⟶ target f :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).symm
    (multiply Y ≫ pairArrow f)

theorem eta_inv (U : Y.Opens) :
    (unitIso f).inv.app (f ⁻¹ᵁ U) (1 : Γ(X, f ⁻¹ᵁ U)) = pulledOne f U := by
  have h : eta f ≫ (pushforward f).map (unitIso f).hom =
      unitArrow f :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom
  have h' : unitArrow f ≫
      (pushforward f).map (unitIso f).inv = eta f := by
    rw [← h, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  have hh := congrArg (fun a : O Y ⟶ (pushforward f).obj (P f) =>
    a.app U (1 : Γ(Y,U))) h'
  change (unitIso f).inv.app (f ⁻¹ᵁ U) (f.app U (1 : Γ(Y,U))) = pulledOne f U at hh
  rw [map_one] at hh
  exact hh

theorem normalize :
    (unitIso f).inv ≫ (pullback f).map (e Y) ≫ comparison f =
      e X ≫ tensorMap (unitIso f).inv (unitIso f).inv := by
  rw [← cancel_epi (unitIso f).hom, Iso.hom_inv_id_assoc]
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, comparison, Equiv.apply_symm_apply,
    ← Category.assoc, e_multiply, Category.id_comp]
  change pairArrow f = eta f ≫ (pushforward f).map
    ((unitIso f).hom ≫ e X ≫ tensorMap (unitIso f).inv (unitIso f).inv)
  rw [Functor.map_comp, ← Category.assoc]
  have h : eta f ≫ (pushforward f).map (unitIso f).hom = unitArrow f :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom
  rw [h]
  apply (SheafOfModules.unitHomEquiv ((pushforward f).obj (target f))).injective
  unfold pairArrow
  rw [Equiv.apply_symm_apply]
  apply PresheafOfModules.sections_ext
  intro U
  change pure (P f) (P f) _ (pulledOne f U.unop) (pulledOne f U.unop) =
    (tensorMap (unitIso f).inv (unitIso f).inv).app (f ⁻¹ᵁ U.unop)
      ((e X).app (f ⁻¹ᵁ U.unop) (f.app U.unop (1 : Γ(Y,U.unop))))
  rw [map_one, e_section, tensorMap_pure, eta_inv]

end
end Q473.CE74.TensorNormalize
#print axioms Q473.CE74.TensorNormalize.normalize
#print axioms Q473.CE74.TensorNormalize.tensorMap_pure
