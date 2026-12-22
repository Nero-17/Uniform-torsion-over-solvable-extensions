import Q473Plus.Effect.LocalFrameInverse
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Opposite
noncomputable section
set_option maxHeartbeats 800000 in
theorem local_frame_of_bijective {X : Scheme.{0}} (L : X.Modules) (V : X.Opens) (s : Γ(L,V))
    (h : ∀ (W : X.Opens) (g : W ≤ V), Function.Bijective
      (fun a : Γ(X,W) => a • L.presheaf.map (homOfLE g).op s)) :
    Nonempty (SheafOfModules.over L V ≅ SheafOfModules.unit _) := by
  let e := fun (W : X.Opens) (g : W ≤ V) =>
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(X,W) Γ(L,W)
      (L.presheaf.map (homOfLE g).op s)) (h W g)
  let f := fun (W : X.Opens) (g : W ≤ V) => (e W g).symm.toLinearMap
  have inv (W : X.Opens) (g : W ≤ V) (z : Γ(L,W)) :
      f W g z • L.presheaf.map (homOfLE g).op s = z :=
    (e W g).apply_symm_apply z
  have nat {U W : X.Opens} (g : U ≤ V) (i : W ⟶ U) (z : Γ(L,U)) :
      X.presheaf.map i.op (f U g z) = f W (i.le.trans g) (L.presheaf.map i.op z) := by
    apply (h W (i.le.trans g)).injective
    dsimp only
    rw [inv]
    rw [show L.presheaf.map (homOfLE (i.le.trans g)).op s =
        L.presheaf.map i.op (L.presheaf.map (homOfLE g).op s) by
      rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]; rfl]
    exact ((underlyingModule L).map_smul i.op (f U g z) _).symm.trans
      (congrArg (fun y => L.presheaf.map i.op y) (inv U g z))
  let t := s
  let toUnit : SheafOfModules.over L V ⟶ SheafOfModules.unit _ :=
    { val := PresheafOfModules.homMk {
        app := fun W => AddCommGrpCat.ofHom (f W.unop.left W.unop.hom.le).toAddMonoidHom
        naturality := by
          intro U W i
          ext s
          exact (nat U.unop.hom.le i.unop.left s).symm
      } (by intro W r s; exact (f W.unop.left W.unop.hom.le).map_smul r s) }
  let ofUnit : SheafOfModules.unit (X.ringCatSheaf.over V) ⟶ SheafOfModules.over L V :=
    { val := PresheafOfModules.homMk {
        app := fun W => AddCommGrpCat.ofHom
          (show Γ(X,W.unop.left) →+ Γ(L,W.unop.left) from
            AddMonoidHom.mk' (fun r => r • L.presheaf.map W.unop.hom.op t) (fun _ _ => add_smul _ _ _))
        naturality := by
          intro U W i
          ext r
          change Γ(X,U.unop.left) at r
          change X.presheaf.map i.unop.left.op r • L.presheaf.map W.unop.hom.op t =
            L.presheaf.map i.unop.left.op (r • L.presheaf.map U.unop.hom.op t)
          rw [show L.presheaf.map W.unop.hom.op t = L.presheaf.map i.unop.left.op
              (L.presheaf.map U.unop.hom.op t) by
            rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]; rfl]
          exact ((underlyingModule L).map_smul _ _ _).symm
      } (by intro W r s; change Γ(X,W.unop.left) at r s; exact mul_smul r s (L.presheaf.map W.unop.hom.op t)) }
  have inv₁ : toUnit ≫ ofUnit = 𝟙 _ := by
    ext W z
    exact inv _ W.unop.hom.le z
  have inv₂ : ofUnit ≫ toUnit = 𝟙 _ := by
    ext W
    exact (e W.unop.left W.unop.hom.le).symm_apply_apply 1
  exact ⟨⟨toUnit,ofUnit,inv₁,inv₂⟩⟩
end
end Q473Plus.Effect.Payload
