import Q473Plus.Effect.NormalizedFrames
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
  (f : SheafOfModules.over M U ≅ SheafOfModules.unit _)

def isoCoord (V : X.Opens) (s : Γ(M,V)) : Γ(X,V ⊓ U) :=
  f.hom.val.app (op (Over.mk (homOfLE (inf_le_right : V ⊓ U ≤ U))))
    (M.presheaf.map (homOfLE inf_le_left).op s)

theorem isoCoord_res {V W : X.Opens} (g : W ≤ V) (s : Γ(M,V)) :
    isoCoord M U f W (M.presheaf.map (homOfLE g).op s) =
      X.presheaf.map (homOfLE (inf_le_inf g (le_refl U))).op (isoCoord M U f V s) := by
  let i : Over.mk (homOfLE (inf_le_right : W ⊓ U ≤ U)) ⟶
      Over.mk (homOfLE (inf_le_right : V ⊓ U ≤ U)) :=
    Over.homMk (homOfLE (inf_le_inf g (le_refl U)))
  have h := ConcreteCategory.congr_hom (f.hom.val.naturality i.op)
    (M.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op s)
  unfold isoCoord
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  change f.hom.val.app (op (Over.mk (homOfLE (inf_le_right : W ⊓ U ≤ U)))) (M.presheaf.map (homOfLE (inf_le_inf g (le_refl U))).op
    (M.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op s)) = _ at h
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp] at h
  exact h

theorem isoCoord_one :
    isoCoord M U f U (frameOfIso M U f) = 1 := by
  let i : Over.mk (homOfLE (inf_le_right : U ⊓ U ≤ U)) ⟶ Over.mk (𝟙 U) :=
    Over.homMk (homOfLE inf_le_left)
  have h := ConcreteCategory.congr_hom (f.hom.val.naturality i.op) (frameOfIso M U f)
  change isoCoord M U f U (frameOfIso M U f) = X.presheaf.map
    (homOfLE (inf_le_left : U ⊓ U ≤ U)).op
    (f.hom.val.app (op (Over.mk (𝟙 U))) (frameOfIso M U f)) at h
  have q := congrArg (fun z => z.val.app (op (Over.mk (𝟙 U)))) f.inv_hom_id
  have e : f.hom.val.app (op (Over.mk (𝟙 U))) (frameOfIso M U f) = (1 : Γ(X,U)) :=
    ConcreteCategory.congr_hom q (1 : Γ(X,U))
  rw [h,e,map_one]
end
end Q473Plus.Effect.Payload
