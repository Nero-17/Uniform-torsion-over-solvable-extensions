import s10_2557_tensor_normalize

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules Q473.CE74.TensorLine Q473.CE74.TensorNormalize
open scoped TensorProduct MonoidalCategory
namespace Q473.CE74.TensorFrameBridge
noncomputable section
universe u
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}}

def unitPair (X : Scheme.{u}) : O X ≅ line (O X) (O X) where
  hom := e X
  inv := multiply X
  hom_inv_id := e_multiply X
  inv_hom_id := by
    apply ((adj X).homEquiv (raw (O X) (O X)) _).injective
    rw [Adjunction.homEquiv_naturality_right]
    unfold multiply
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
    let F := SheafOfModules.forget X.ringCatSheaf ⋙ PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)
    let A : SheafOfModules.{u} X.ringCatSheaf := line (O X) (O X)
    let η := (adj X).unit.app (raw (O X) (O X))
    change (rawUnit X).hom ≫ (rawUnit X).inv ≫ η = η ≫ F.map (𝟙 A)
    rw [Iso.hom_inv_id_assoc]
    exact ((congrArg (fun k : F.obj A ⟶ F.obj A => η ≫ k) (F.map_id A)).trans
      (Category.comp_id η)).symm

def pairIso {M N : X.Modules} (s : O X ≅ M) (t : O X ≅ N) :
    line (O X) (O X) ≅ line M N :=
  let a : (O X).val ≅ M.val := (SheafOfModules.forget X.ringCatSheaf).mapIso s
  let b : (O X).val ≅ N.val := (SheafOfModules.forget X.ringCatSheaf).mapIso t
  (PresheafOfModules.sheafification (R := X.ringCatSheaf)
    (𝟙 X.ringCatSheaf.obj)).mapIso
      (MonoidalCategory.tensorIso (C := PresheafOfModulesOfCommRing.{u} X.presheaf) a b)

def frame {M N : X.Modules} (s : O X ≅ M) (t : O X ≅ N) :
    O X ≅ line M N := unitPair X ≪≫ pairIso s t

theorem frame_one {M N : X.Modules} (s : O X ≅ M) (t : O X ≅ N) (U : X.Opens) :
    (frame s t).hom.app U (1 : Γ(X,U)) =
      pure M N U (s.hom.app U (1 : Γ(X,U))) (t.hom.app U (1 : Γ(X,U))) := by
  change (tensorMap s.hom t.hom).app U ((e X).app U (1 : Γ(X,U))) = _
  rw [e_section, tensorMap_pure]

theorem unit_ext {M : X.Modules} {a b : O X ⟶ M}
    (h : ∀ U : X.Opens, a.app U (1 : Γ(X,U)) = b.app U (1 : Γ(X,U))) : a = b := by
  apply (SheafOfModules.unitHomEquiv M).injective
  apply PresheafOfModules.sections_ext
  intro U
  exact h U.unop

theorem pure_scale {M N : X.Modules} (U : X.Opens) (a b : Γ(X,U))
    (x : Γ(M,U)) (y : Γ(N,U)) :
    pure M N U (a • x) (b • y) = (b * a) • pure M N U x y := by
  change sectionMap M N U ((a • x) ⊗ₜ[Γ(X,U)] (b • y)) =
    (b * a) • sectionMap M N U (x ⊗ₜ[Γ(X,U)] y)
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← mul_smul,
    ← TensorProduct.smul_tmul']
  exact (sectionMap M N U).map_smul (b * a) (x ⊗ₜ[Γ(X,U)] y)

theorem act {M : X.Modules} (s : O X ⟶ M) (U : X.Opens) (a : Γ(X,U)) :
    s.app U a = a • s.app U (1 : Γ(X,U)) := by
  have h := s.app_smul a (1 : Γ(X,U))
  change s.app U ((a * (1 : Γ(X,U))) : Γ(X,U)) = _ at h
  simpa only [mul_one] using h

theorem changeFrame {M N : X.Modules} (s : O X ≅ M) (t : O X ≅ N)
    (a b : O X ≅ O X) :
    (frame (a ≪≫ s) (b ≪≫ t)).hom = a.hom ≫ b.hom ≫ (frame s t).hom := by
  apply unit_ext
  intro U
  rw [frame_one]
  let r : Γ(X,U) := a.hom.app U (1 : Γ(X,U))
  let q : Γ(X,U) := b.hom.app U (1 : Γ(X,U))
  change pure M N U (s.hom.app U r) (t.hom.app U q) =
    (frame s t).hom.app U (b.hom.app U r)
  rw [act s.hom, act t.hom, pure_scale, act b.hom, act (frame s t).hom, frame_one]
  change (q * r) • _ = (r * q) • _
  rw [mul_comm q r]

def pulled (f : X ⟶ Y) {M : Y.Modules} (s : O Y ≅ M) :
    O X ≅ (pullback f).obj M := (unitIso f).symm ≪≫ (pullback f).mapIso s

def bridge (f : X ⟶ Y) {M N : Y.Modules} (s : O Y ≅ M) (t : O Y ≅ N) :
    (pullback f).obj (line M N) ≅ line ((pullback f).obj M) ((pullback f).obj N) :=
  (pulled f (frame s t)).symm ≪≫ frame (pulled f s) (pulled f t)

theorem transport (f : X ⟶ Y) {M N : Y.Modules} (s : O Y ≅ M) (t : O Y ≅ N) :
    (unitIso f).inv ≫ (pullback f).map (frame s t).hom ≫ (bridge f s t).hom =
      (frame (pulled f s) (pulled f t)).hom := by
  rw [← Category.assoc]
  exact (pulled f (frame s t)).hom_inv_id_assoc _

theorem transport_one (f : X ⟶ Y) {M N : Y.Modules} (s : O Y ≅ M) (t : O Y ≅ N)
    (U : X.Opens) :
    ((unitIso f).inv ≫ (pullback f).map (frame s t).hom ≫ (bridge f s t).hom).app U
      (1 : Γ(X,U)) = pure _ _ U ((pulled f s).hom.app U (1 : Γ(X,U)))
        ((pulled f t).hom.app U (1 : Γ(X,U))) := by
  rw [transport, frame_one]

theorem changePulled (f : X ⟶ Y) {M : Y.Modules} (s : O Y ≅ M) (a : O Y ≅ O Y) :
    pulled f (a ≪≫ s) = (pulled f a ≪≫ unitIso f) ≪≫ pulled f s := by
  apply Iso.ext
  simp [pulled]

theorem independent (f : X ⟶ Y) {M N : Y.Modules}
    (s s' : O Y ≅ M) (t t' : O Y ≅ N) :
    (bridge f s' t').hom = (bridge f s t).hom := by
  let a := s' ≪≫ s.symm
  let b := t' ≪≫ t.symm
  have ha : a ≪≫ s = s' := by simp [a]
  have hb : b ≪≫ t = t' := by simp [b]
  rw [← ha, ← hb]
  apply (cancel_epi (pulled f (frame (a ≪≫ s) (b ≪≫ t))).hom).mp
  change ((unitIso f).inv ≫ (pullback f).map (frame (a ≪≫ s) (b ≪≫ t)).hom) ≫ _ =
    ((unitIso f).inv ≫ (pullback f).map (frame (a ≪≫ s) (b ≪≫ t)).hom) ≫ _
  rw [Category.assoc, transport, changePulled f s a, changePulled f t b,
    changeFrame, changeFrame]
  have h := transport f s t
  rw [← h]
  simp only [pulled, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

theorem reflFrame (Y : Scheme.{u}) :
    (frame (Iso.refl (O Y)) (Iso.refl (O Y))).hom = e Y := by
  apply unit_ext
  intro U
  rw [frame_one, e_section]
  rfl

theorem unit_component (f : X ⟶ Y) :
    (bridge f (Iso.refl (O Y)) (Iso.refl (O Y))).hom = comparison f := by
  apply (cancel_epi (pulled f (frame (Iso.refl (O Y)) (Iso.refl (O Y)))).hom).mp
  rw [show (pulled f (frame (Iso.refl (O Y)) (Iso.refl (O Y)))).hom =
    (unitIso f).inv ≫ (pullback f).map (frame (Iso.refl (O Y)) (Iso.refl (O Y))).hom from rfl,
    Category.assoc, transport, Category.assoc, reflFrame, normalize]
  have u : pulled f (Iso.refl (O Y)) = (unitIso f).symm := by
    apply Iso.ext
    simp [pulled]
  rw [u]
  rfl

theorem restriction (f : X ⟶ Y) {M N : Y.Modules}
    (s s' : O Y ≅ M) (t t' : O Y ≅ N) {U V : X.Opens} (h : V ≤ U)
    (z : Γ((pullback f).obj (line M N), U)) :
    (line ((pullback f).obj M) ((pullback f).obj N)).presheaf.map (homOfLE h).op
      ((bridge f s t).hom.app U z) = (bridge f s' t').hom.app V
        (((pullback f).obj (line M N)).presheaf.map (homOfLE h).op z) := by
  rw [independent f s s' t t']
  exact (ConcreteCategory.congr_hom
    ((bridge f s t).hom.mapPresheaf.naturality (homOfLE h).op) z).symm

end
end Q473.CE74.TensorFrameBridge
#print axioms Q473.CE74.TensorFrameBridge.unit_component
#print axioms Q473.CE74.TensorFrameBridge.restriction
#print axioms Q473.CE74.TensorFrameBridge.transport_one
