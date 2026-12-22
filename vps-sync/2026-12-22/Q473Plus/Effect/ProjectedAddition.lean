import Q473Plus.Effect.AdditionGraphGroup
import Q473Plus.Effect.SmoothGraphIso
namespace Q473Plus.Effect.Atlas.Query
open CategoryTheory AlgebraicGeometry
theorem projected_addition {X Y Z T : Scheme.{0}} (p : X ⟶ Y) [IsIso p]
    (out : X ⟶ Z) {R K : Type} [Field K] {r : ℕ} (c : R → K)
    (G : Query R (Fin 3 × Fin r)) (S : Set (Fin r → K)) [AddCommGroup S]
    (graph : ∀ x y d : S, holds c G (triple x.val y.val d.val) ↔ x + y = d)
    (coord : (T ⟶ Z) → S) (left right : (T ⟶ Y) → S)
    (image : ∀ w : T ⟶ X, holds c G
      (triple (left (w ≫ p)).val (right (w ≫ p)).val (coord (w ≫ out)).val))
    (v : T ⟶ Y) : coord (v ≫ inv p ≫ out) = left v + right v := by
  have h := image (v ≫ inv p)
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h
  exact ((graph _ _ _).mp h).symm
end Q473Plus.Effect.Atlas.Query

