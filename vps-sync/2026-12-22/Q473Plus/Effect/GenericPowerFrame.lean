import Q473Plus.Effect.FullPluriSystem
import Q473Plus.Effect.FrameSpan
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} [IsIntegral X] (M : X.Modules)
    (V : X.Opens) (g : SheafOfModules.over M V ≅ SheafOfModules.unit _)
    (hv : genericPoint X ∈ V)

noncomputable def genericFrame (hv : genericPoint X ∈ V) (g : SheafOfModules.over M V ≅ SheafOfModules.unit _) :
    X.functionField ≃ₗ[X.functionField] stalkSpace M (genericPoint X) := by
  let w : stalkSpace M (genericPoint X) := M.presheaf.germ V _ hv (frameOfIso M V g)
  let f : X.functionField →ₗ[X.functionField] stalkSpace M (genericPoint X) :=
    LinearMap.toSpanSingleton X.functionField _ w
  apply LinearEquiv.ofBijective f
  constructor
  · intro a b h
    have hw : w ≠ 0 := frame_germ_ne M V g hv
    exact (smul_left_injective X.functionField hw) h
  · intro y
    have h := frame_spans M (frameOfIso M V g) (iso_local_frame M V g) (genericPoint X) hv
    have mem : y ∈ Submodule.span X.functionField ({w} : Set (stalkSpace M (genericPoint X))) := by
      change y ∈ Submodule.span (X.presheaf.stalk (genericPoint X)) {w}
      rw [show Submodule.span (X.presheaf.stalk (genericPoint X)) {w} = ⊤ from h]
      trivial
    exact Submodule.mem_span_singleton.mp mem
end Q473Plus.Effect.Payload
