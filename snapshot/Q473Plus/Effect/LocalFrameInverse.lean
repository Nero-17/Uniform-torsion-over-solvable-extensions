import Q473Plus.Effect.TransitionComparison
import Q473Plus.Effect.FixedCanonical
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Opposite
noncomputable section
variable {X : Scheme.{0}} (L : X.Modules) (V : X.Opens)
  (f : ∀ W : X.Opens, W ≤ V → (Γ(L,W) →ₗ[Γ(X,W)] Γ(X,W)))
  (nat : ∀ {U W : X.Opens} (g : U ≤ V) (i : W ⟶ U) (s : Γ(L,U)),
    X.presheaf.map i.op (f U g s) = f W (i.le.trans g) (L.presheaf.map i.op s))
  (t : Γ(L,V)) (one : f V le_rfl t = 1)

include nat one in
theorem local_frame_inverse (line : isLineModule L) (W : X.Opens) (g : W ≤ V)
    (s : Γ(L,W)) :
    f W g s • L.presheaf.map (homOfLE g).op t = s := by
  choose U hu e using line
  have cov : W ≤ ⨆ i, W ⊓ U i := fun p hp =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨p,hp,hu p⟩
  apply TopCat.Sheaf.eq_of_locally_eq' ⟨_,L.isSheaf⟩ (fun i => W ⊓ U i) W
    (fun _ => homOfLE inf_le_left) cov
  intro i
  let h : W ⊓ U i ≤ W := inf_le_left
  let r := L.presheaf.map (homOfLE h).op
  let z := L.presheaf.map (homOfLE g).op t
  change r (f W g s • z) = r s
  have rs : r (f W g s • z) = f _ (h.trans g) (r s) • r z := by
    rw [← nat g (homOfLE h)]
    exact (underlyingModule L).map_smul (homOfLE h).op _ _
  have hz : f _ (h.trans g) (r z) = 1 := by
    change f _ (h.trans g) (L.presheaf.map (homOfLE h).op (L.presheaf.map (homOfLE g).op t)) = 1
    rw [← nat g (homOfLE h),← nat le_rfl (homOfLE g),one,map_one,map_one]
  obtain ⟨a,ha⟩ := iso_local_frame L (U i) (e i).some (W ⊓ U i) inf_le_right (r s)
  obtain ⟨b,hb⟩ := iso_local_frame L (U i) (e i).some (W ⊓ U i) inf_le_right (r z)
  rw [rs,← ha,← hb,map_smul,smul_eq_mul,smul_smul]
  rw [← hb,map_smul,smul_eq_mul] at hz
  rw [mul_assoc,mul_comm _ b,hz,mul_one]

include nat one in
theorem local_frame_of_unit (line : isLineModule L) :
    ∃ e : SheafOfModules.over L V ≅ SheafOfModules.unit _, frameOfIso L V e = t := by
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
    ext W s
    exact local_frame_inverse L V f nat t one line _ W.unop.hom.le s
  have inv₂ : ofUnit ≫ toUnit = 𝟙 _ := by
    ext W
    change f W.unop.left W.unop.hom.le ((1 : Γ(X,W.unop.left)) • L.presheaf.map W.unop.hom.op t) = 1
    rw [map_smul,← nat le_rfl W.unop.hom,one,map_one,smul_eq_mul,mul_one]
  refine ⟨⟨toUnit,ofUnit,inv₁,inv₂⟩,?_⟩
  change (1 : Γ(X,V)) • L.presheaf.map (𝟙 V).op t = t
  rw [one_smul,op_id,CategoryTheory.Functor.map_id]
  rfl
end
end Q473Plus.Effect.Payload
