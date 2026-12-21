import Mathlib
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Q473Plus.Cad
variable {X Y B P Q S R T : Scheme.{0}} {p : X ⟶ B} {q : Y ⟶ B}
theorem common_refinement_unique95
    (a : S ⟶ P) (b : S ⟶ Q) (u : P ⟶ pullback p q) (v : Q ⟶ pullback p q)
    (hl : a ≫ u ≫ pullback.fst p q = b ≫ v ≫ pullback.fst p q)
    (hr : a ≫ u ≫ pullback.snd p q = b ≫ v ≫ pullback.snd p q)
    : a ≫ u = b ≫ v := by
  apply pullback.hom_ext
  · simpa only [Category.assoc] using hl
  · simpa only [Category.assoc] using hr
end Q473Plus.Cad
