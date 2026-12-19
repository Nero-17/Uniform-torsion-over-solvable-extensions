import Q473Plus.Effect.OneContact
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory MonoidalCategory
noncomputable section
variable {X : Scheme.{0}}

def rawIso {M N : X.Modules} (f : M ≅ N) : underlyingModule M ≅ underlyingModule N where
  hom := f.hom.val
  inv := f.inv.val
  hom_inv_id := congrArg (fun a : M ⟶ M => a.val) f.hom_inv_id
  inv_hom_id := congrArg (fun a : N ⟶ N => a.val) f.inv_hom_id

def tensorTransport {D E : X.Modules} (eq : D ≅ E) (Q : X.Modules) :
    tensorLine D Q ≅ tensorLine E Q :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
    ((rawIso eq) ⊗ᵢ (Iso.refl (underlyingModule Q)))

theorem identity_presentation (D P Q : X.Modules) (e : Nonempty (tensorLine D Q ≅ P)) :
    Nonempty (tensorLine ((Scheme.Modules.pullback (𝟙 X)).obj D) Q ≅ P) := by
  obtain ⟨f⟩ := e
  exact ⟨tensorTransport ((Scheme.Modules.pullbackId X).app D) Q ≪≫ f⟩

theorem identity_over (U : X.Opens) : IsIso ((𝟙 X) ∣_ U) := by
  infer_instance
end
end Q473Plus.Effect.Payload
