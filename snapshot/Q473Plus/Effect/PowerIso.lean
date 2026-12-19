import Q473Plus.Effect.PowerTriv
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory MonoidalCategory
noncomputable section
variable {X : Scheme.{0}} {D E : X.Modules}

private def powerRawIso (e : D ≅ E) : underlyingModule D ≅ underlyingModule E where
  hom := e.hom.val
  inv := e.inv.val
  hom_inv_id := congrArg (fun a : D ⟶ D => a.val) e.hom_inv_id
  inv_hom_id := congrArg (fun a : E ⟶ E => a.val) e.inv_hom_id

def linePowerIso (e : D ≅ E) : ∀ n : ℕ, linePower D n ≅ linePower E n
  | 0 => Iso.refl _
  | n+1 => (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
      (powerRawIso (linePowerIso e n) ⊗ᵢ powerRawIso e)
end
end Q473Plus.Effect.Payload

