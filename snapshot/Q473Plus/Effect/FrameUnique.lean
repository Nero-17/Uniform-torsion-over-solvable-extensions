import Q473Plus.Effect.PowerTriv
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
  (f : SheafOfModules.over M U ≅ SheafOfModules.unit _)

theorem frame_unique {V : X.Opens} (g : V ≤ U) (a b : Γ(X,V))
    (h : a • M.presheaf.map (homOfLE g).op (frameOfIso M U f) =
         b • M.presheaf.map (homOfLE g).op (frameOfIso M U f)) : a = b := by
  let W := Over.mk (homOfLE g)
  let i : W ⟶ Over.mk (𝟙 U) := Over.homMk (homOfLE g)
  have eq : M.presheaf.map (homOfLE g).op (frameOfIso M U f) =
      f.inv.val.app (op W) (1 : Γ(X,V)) := by
    have t := ConcreteCategory.congr_hom (f.inv.val.naturality i.op) (1 : Γ(X,U))
    change f.inv.val.app (op W) (X.presheaf.map (homOfLE g).op (1 : Γ(X,U))) =
      M.presheaf.map (homOfLE g).op (frameOfIso M U f) at t
    rw [map_one] at t
    exact t.symm
  have law (r : Γ(X,V)) : f.inv.val.app (op W) r =
      r • M.presheaf.map (homOfLE g).op (frameOfIso M U f) := by
    have lin := (f.inv.val.app (op W)).hom.map_smul r (1 : Γ(X,V))
    change f.inv.val.app (op W) (r * 1 : Γ(X,V)) = r • (show Γ(M,V) from f.inv.val.app (op W) (1 : Γ(X,V))) at lin
    rw [mul_one] at lin
    rw [eq]
    exact lin
  have left (r : Γ(X,V)) : f.hom.val.app (op W) (f.inv.val.app (op W) r) = r :=
    ConcreteCategory.congr_hom (congrArg (fun z => z.val.app (op W)) f.inv_hom_id) (show (SheafOfModules.unit (X.ringCatSheaf.over U)).val.obj (op W) from r)
  rw [← law,← law] at h
  exact (left a).symm.trans ((congrArg (f.hom.val.app (op W)) h).trans (left b))

theorem local_coefficient (s : Γ(M,⊤)) :
    ∃ a : Γ(X,U), M.presheaf.map (homOfLE le_top).op s = a • frameOfIso M U f := by
  obtain ⟨a,ha⟩ := iso_local_frame M U f U le_rfl (M.presheaf.map (homOfLE le_top).op s)
  rw [show homOfLE (le_refl U) = 𝟙 U from rfl,op_id,M.presheaf.map_id] at ha
  exact ⟨a,ha.symm⟩
end
end Q473Plus.Effect.Payload
