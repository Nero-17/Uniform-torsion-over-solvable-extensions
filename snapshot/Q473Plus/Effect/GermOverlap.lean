import Q473Plus.Effect.OverlapFormula
import Mathlib.AlgebraicGeometry.FunctionField
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {J : Type} {n : ℕ} {S : Type} [Field S]
  (M : X.Modules) (U : J → X.Opens) (u : ∀ j, Γ(M,U j))
  (r : ∀ j, Fin n → Γ(X,U j))
  (p : X) (hp : ∀ i, p ∈ U i) (e : X.presheaf.stalk p ≃+* S)

theorem germ_overlap (factor : J → S) (value : Fin n → S)
    (transition : ∀ i j, Γ(X,U i ⊓ U j))
    (ratio : ∀ i j, e (X.presheaf.germ (U i ⊓ U j) p ⟨hp i,hp j⟩ (transition i j)) *
      factor i = factor j)
    (frame : ∀ i j, M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (u i) =
      transition i j • M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (u j))
    (coord : ∀ i k, e (X.presheaf.germ (U i) p (hp i) (r i k)) = value k * factor i)
    (k : Fin n) (i j : J) :
      M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (r i k • u i) =
      M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (r j k • u j) := by
  let ev := fun a b => e.toRingHom.comp
    (X.presheaf.germ (U a ⊓ U b) p ⟨hp a,hp b⟩).hom
  refine overlap_formula M U u r ev (fun a b => e.injective.comp
    (germ_injective_of_isIntegral X p (show p ∈ U a ⊓ U b from ⟨hp a,hp b⟩)))
    factor value transition ratio frame ?_ ?_ k i j
  · intro a b l
    change e (X.presheaf.germ _ p _ (X.presheaf.map _ (r a l))) = _
    rw [← ConcreteCategory.comp_apply]
    erw [X.presheaf.germ_res]
    exact coord a l
  · intro a b l
    change e (X.presheaf.germ _ p _ (X.presheaf.map _ (r b l))) = _
    rw [← ConcreteCategory.comp_apply]
    erw [X.presheaf.germ_res]
    exact coord b l
end
end Q473Plus.Effect.Payload
