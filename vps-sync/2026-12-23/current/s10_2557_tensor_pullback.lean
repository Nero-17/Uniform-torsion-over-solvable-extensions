import Mathlib

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
namespace Q473.CE74.PullbackFrames
noncomputable section
universe u
variable {X Y Z A B : Scheme.{u}}

abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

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
    (pullback f).obj (structureModule Y) ≅ structureModule X := by
  exact @asIso _ _ _ _ (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) (unitIsIso f)

def pullFrame (f : X ⟶ Y) {M : Y.Modules} (s : structureModule Y ≅ M) :
    structureModule X ≅ (pullback f).obj M :=
  (unitIso f).symm ≪≫ (pullback f).mapIso s

def chartFrame (f : X ⟶ Y) (j : A ⟶ Y) (k : B ⟶ X) (h : B ⟶ A)
    (square : h ≫ j = k ≫ f) {M : Y.Modules}
    (s : structureModule A ≅ (pullback j).obj M) :
    structureModule B ≅ (pullback k).obj ((pullback f).obj M) :=
  pullFrame h s ≪≫ (pullbackComp h j).app M ≪≫ (pullbackCongr square).app M ≪≫
    (pullbackComp k f).symm.app M

open CategoryTheory.Prod

abbrev TensorOp (S : Scheme.{u}) := S.Modules × S.Modules ⥤ S.Modules

def tensorArrow {S : Scheme.{u}} (T : TensorOp S)
    (e : structureModule S ≅ T.obj (structureModule S, structureModule S))
    {M N : S.Modules} (s : structureModule S ≅ M) (t : structureModule S ≅ N) :
    structureModule S ⟶ T.obj (M, N) :=
  e.hom ≫ T.map (s.hom ×ₘ t.hom)

theorem tensor_frame (f : X ⟶ Y) (T : TensorOp Y) (V : TensorOp X)
    (c : T ⋙ pullback f ≅ (pullback f).prod (pullback f) ⋙ V)
    (e : structureModule Y ≅ T.obj (structureModule Y, structureModule Y))
    (d : structureModule X ≅ V.obj (structureModule X, structureModule X))
    (normalize : (unitIso f).inv ≫ (pullback f).map e.hom ≫
      c.hom.app (structureModule Y, structureModule Y) =
      d.hom ≫ V.map ((unitIso f).inv ×ₘ (unitIso f).inv))
    {M N : Y.Modules} (s : structureModule Y ≅ M) (t : structureModule Y ≅ N) :
    (unitIso f).inv ≫ (pullback f).map (tensorArrow T e s t) ≫ c.hom.app (M,N) =
      tensorArrow V d (pullFrame f s) (pullFrame f t) := by
  have h := c.hom.naturality (s.hom ×ₘ t.hom)
  change (pullback f).map (T.map (s.hom ×ₘ t.hom)) ≫ c.hom.app (M,N) =
    c.hom.app (structureModule Y, structureModule Y) ≫
      V.map ((pullback f).map s.hom ×ₘ (pullback f).map t.hom) at h
  unfold tensorArrow
  rw [Functor.map_comp, Category.assoc, h, ← Category.assoc ((pullback f).map e.hom),
    ← Category.assoc, normalize, Category.assoc, ← V.map_comp]
  rfl

theorem frame_restriction {S : Scheme.{u}} {M : S.Modules}
    (s : structureModule S ≅ M) {U V : S.Opens} (h : V ≤ U)
    (r : Γ(structureModule S, U)) :
    M.presheaf.map (homOfLE h).op (s.hom.app U r) =
      s.hom.app V ((structureModule S).presheaf.map (homOfLE h).op r) :=
  (ConcreteCategory.congr_hom (s.hom.mapPresheaf.naturality (homOfLE h).op) r).symm

theorem chart_restriction (f : X ⟶ Y) (j : A ⟶ Y) (k : B ⟶ X) (h : B ⟶ A)
    (square : h ≫ j = k ≫ f) {M : Y.Modules}
    (s : structureModule A ≅ (pullback j).obj M)
    {U V : B.Opens} (l : V ≤ U) (r : Γ(structureModule B,U)) :
    ((pullback k).obj ((pullback f).obj M)).presheaf.map (homOfLE l).op
        ((chartFrame f j k h square s).hom.app U r) =
      (chartFrame f j k h square s).hom.app V
        ((structureModule B).presheaf.map (homOfLE l).op r) :=
  frame_restriction _ l r

def common {W : Scheme.{u}} (i : B ⟶ X) (g : X ⟶ Y) (j : A ⟶ X) (l : Z ⟶ Y)
    (k : W ⟶ B) (h : W ⟶ A) (r : W ⟶ Z)
    (sx : h ≫ j = k ≫ i) (sy : r ≫ l = k ≫ (i ≫ g))
    {M : X.Modules} {N : Y.Modules}
    (s : structureModule A ≅ (pullback j).obj M)
    (t : structureModule Z ≅ (pullback l).obj N) :=
  (chartFrame i j k h sx s, chartFrame (i ≫ g) l k r sy t)

end
end Q473.CE74.PullbackFrames
#print axioms Q473.CE74.PullbackFrames.tensor_frame
#print axioms Q473.CE74.PullbackFrames.chart_restriction
#print axioms Q473.CE74.PullbackFrames.common
