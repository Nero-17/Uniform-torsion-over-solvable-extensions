import Q473Plus.Effect.PairedSystems
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
  (f : SheafOfModules.over M U ≅ SheafOfModules.unit _)

def frameOfIso : Γ(M,U) :=
  (f.inv.val.app (op (Over.mk (𝟙 U)))) (1 : Γ(X,U))

theorem iso_local_frame (V : X.Opens) (g : V ≤ U) (s : Γ(M,V)) :
    ∃ a : Γ(X,V), a • M.presheaf.map (homOfLE g).op (frameOfIso M U f) = s := by
  let W := Over.mk (homOfLE g)
  let i : W ⟶ Over.mk (𝟙 U) := Over.homMk (homOfLE g)
  let a : Γ(X,V) := f.hom.val.app (op W) s
  refine ⟨a, ?_⟩
  have eq : M.presheaf.map (homOfLE g).op (frameOfIso M U f) =
      f.inv.val.app (op W) (1 : Γ(X,V)) := by
    have h := ConcreteCategory.congr_hom (f.inv.val.naturality i.op) (1 : Γ(X,U))
    change f.inv.val.app (op W) (X.presheaf.map (homOfLE g).op (1 : Γ(X,U))) =
      M.presheaf.map (homOfLE g).op (frameOfIso M U f) at h
    rw [map_one] at h
    exact h.symm
  rw [eq]
  have lin := (f.inv.val.app (op W)).hom.map_smul a (1 : Γ(X,V))
  let w : Γ(M,V) := f.inv.val.app (op W) (1 : Γ(X,V))
  change f.inv.val.app (op W) (a * 1 : Γ(X,V)) = a • w at lin
  rw [mul_one] at lin
  change a • w = s
  rw [← lin]
  have idW := congrArg (fun z => z.val.app (op W)) f.hom_inv_id
  have result := ConcreteCategory.congr_hom idW (show (SheafOfModules.over M U).val.obj (op W) from s)
  exact result
end
end Q473Plus.Effect.Payload
