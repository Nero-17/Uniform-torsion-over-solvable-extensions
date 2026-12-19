import Q473Plus.Effect.IsoCoord
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X Y : Scheme.{0}} (M : X.Modules) (U : X.Opens)
  (f : SheafOfModules.over M U ≅ SheafOfModules.unit _)
  (x : Y ⟶ X) (h : ⊤ ≤ x ⁻¹ᵁ U)

include h in
theorem inf_chart (V : X.Opens) : x ⁻¹ᵁ V ≤ x ⁻¹ᵁ (V ⊓ U) :=
  fun z hz => ⟨hz,h (show z ∈ (⊤ : Y.Opens) from trivial)⟩

def evalChart (V : X.Opens) (s : Γ(M,V)) : Γ(Y,x ⁻¹ᵁ V) :=
  x.appLE _ _ (inf_chart U x h V) (isoCoord M U f V s)

theorem evalChart_res {V W : X.Opens} (g : W ≤ V) (s : Γ(M,V)) :
    evalChart M U f x h W (M.presheaf.map (homOfLE g).op s) =
    Y.presheaf.map ((TopologicalSpace.Opens.map x.base).map (homOfLE g)).op
      (evalChart M U f x h V s) := by
  unfold evalChart
  rw [isoCoord_res,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply]
  erw [Scheme.Hom.map_appLE,Scheme.Hom.appLE_map]

theorem evalChart_smul (V : X.Opens) (a : Γ(X,V)) (s : Γ(M,V)) :
    evalChart M U f x h V (a • s) = x.app V a * evalChart M U f x h V s := by
  have eq : isoCoord M U f V (a • s) =
      X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op a * isoCoord M U f V s := by
    unfold isoCoord
    rw [Scheme.Modules.map_smul]
    exact (f.hom.val.app _).hom.map_smul _ _
  unfold evalChart
  rw [eq,map_mul,← ConcreteCategory.comp_apply]
  erw [Scheme.Hom.map_appLE,Scheme.Hom.appLE_eq_app]

theorem evalChart_frame : evalChart M U f x h U (frameOfIso M U f) = 1 := by
  unfold evalChart
  rw [isoCoord_one,map_one]
end
end Q473Plus.Effect.Payload
