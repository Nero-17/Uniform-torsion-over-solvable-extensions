import Q473Plus.Effect.EvalChart
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X Y : Scheme.{0}} (M : X.Modules) (U : X.Opens)
  (f : SheafOfModules.over M U ≅ SheafOfModules.unit _)
  (x : Y ⟶ X) (h : ⊤ ≤ x ⁻¹ᵁ U)

abbrev structureModule (Y : Scheme.{0}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

def chartPush : M ⟶ (Scheme.Modules.pushforward x).obj (structureModule Y) where
  val := {
    app := fun V => ModuleCat.ofHom (X := M.val.obj V) (Y := ((Scheme.Modules.pushforward x).obj (structureModule Y)).val.obj V) {
      toFun := fun s => evalChart M U f x h V.unop s
      map_add' := by
        intro s t
        change evalChart M U f x h V.unop (s+t) =
          evalChart M U f x h V.unop s + evalChart M U f x h V.unop t
        unfold evalChart isoCoord
        erw [map_add (M.presheaf.map _).hom, map_add (f.hom.val.app _).hom, map_add]
      map_smul' := fun a s => evalChart_smul M U f x h V.unop a s }
    naturality := by
      intro V W g
      ext s
      exact evalChart_res M U f x h g.unop.le s }

def chartPull : (Scheme.Modules.pullback x).obj M ⟶ structureModule Y :=
  ((Scheme.Modules.pullbackPushforwardAdjunction x).homEquiv _ _).symm (chartPush M U f x h)

theorem chartPull_app (V : X.Opens) (s : Γ(M,V)) :
    (chartPull M U f x h).app (x ⁻¹ᵁ V)
      (((Scheme.Modules.pullbackPushforwardAdjunction x).unit.app M).app V s) =
      evalChart M U f x h V s := by
  have he := ((Scheme.Modules.pullbackPushforwardAdjunction x).homEquiv M
    (structureModule Y)).apply_symm_apply (chartPush M U f x h)
  rw [Adjunction.homEquiv_unit] at he
  exact ConcreteCategory.congr_hom (congrArg (fun z => Scheme.Modules.Hom.app z V) he) s
end
end Q473Plus.Effect.Payload
