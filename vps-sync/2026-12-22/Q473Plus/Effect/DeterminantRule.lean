import Q473Plus.Effect.SmoothTransitions
import Q473Plus.Effect.FixedCanonical
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {J F : Type} [Field F] {U : J → X.Opens}
  {V : Type} [AddCommGroup V] [Module F V] {n : ℕ}

theorem determinant_frame_rule (a : Transitions U)
    (p : X) (hp : ∀ i, p ∈ U i) (e : X.presheaf.stalk p ≃+* F)
    (b : J → Basis (Fin n) F V) (reference : Basis (Fin n) F V)
    (det : ∀ i j, e (X.presheaf.germ (U i ⊓ U j) p ⟨hp i,hp j⟩ (a.val i j)) =
      (b j).det (b i))
    (M : X.Modules) (f : ∀ i, SheafOfModules.over M (U i) ≅ SheafOfModules.unit _)
    (v : stalkSpace M p ≃ₗ[X.presheaf.stalk p] X.presheaf.stalk p)
    (value : ∀ i, e (v (M.presheaf.germ _ p (hp i) (frameOfIso M (U i) (f i)))) =
      reference.det (b i)) (i j : J) :
    M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (frameOfIso M (U i) (f i)) =
      a.val i j • M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op
        (frameOfIso M (U j) (f j)) := by
  have norm (k : J) : e (v (M.presheaf.germ _ p (hp k) (frameOfIso M (U k) (f k)))) *
      (b k).det reference = 1 := by
    rw [value,reference.det_mul_det,reference.det_self]
  obtain ⟨r,eq,frame⟩ := iso_transition M U f p hp e v (fun k => (b k).det reference) norm i j
  have hr : r = a.val i j := by
    apply germ_injective_of_isIntegral X p (show p ∈ U i ⊓ U j from ⟨hp i,hp j⟩)
    apply e.injective
    apply mul_right_cancel₀ ((b i).isUnit_det reference).ne_zero
    rw [eq,det,(b j).det_mul_det]
  exact hr ▸ frame
end
end Q473Plus.Effect.Payload
