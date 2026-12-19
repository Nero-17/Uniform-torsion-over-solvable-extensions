import Q473Plus.Effect.TensorTriv
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite
noncomputable section
variable {X : Scheme.{0}} (M N : X.Modules) (U : X.Opens)
  (f : SheafOfModules.over M U ≅ SheafOfModules.unit _)
  (g : SheafOfModules.over N U ≅ SheafOfModules.unit _)

def tensorTriv : SheafOfModules.over (tensorLine M N) U ≅ SheafOfModules.unit _ :=
  have := tensorTriv_isIso M N U f g
  (asIso (tensorTrivMap M N U f g)).symm

def lineProduct (s : Γ(M,U)) (t : Γ(N,U)) : Γ(tensorLine M N,U) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    (rawTensor M N)).app (op U) (TensorProduct.tmul (Γ(X,U)) s t)

theorem tensor_frame :
    frameOfIso (tensorLine M N) U (tensorTriv M N U f g) =
      lineProduct M N U (frameOfIso M U f) (frameOfIso N U g) := by
  rfl
end
end Q473Plus.Effect.Payload
