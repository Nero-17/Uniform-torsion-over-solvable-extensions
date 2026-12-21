import Mathlib
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Q473Plus.Cad
variable {X Y B P Q S R T : Scheme.{0}} {p : X ⟶ B} {q : Y ⟶ B}
theorem double_affine_unique95 (h k : T ⟶ pullback p q)
    (hl : ∀ i j, (T.affineCover.X i).affineCover.f j ≫ T.affineCover.f i ≫ h ≫ pullback.fst p q =
      (T.affineCover.X i).affineCover.f j ≫ T.affineCover.f i ≫ k ≫ pullback.fst p q)
    (hr : ∀ i j, (T.affineCover.X i).affineCover.f j ≫ T.affineCover.f i ≫ h ≫ pullback.snd p q =
      (T.affineCover.X i).affineCover.f j ≫ T.affineCover.f i ≫ k ≫ pullback.snd p q)
    : h = k := by
  apply T.affineCover.hom_ext
  intro i
  apply (T.affineCover.X i).affineCover.hom_ext
  intro j
  apply pullback.hom_ext
  · simpa only [Category.assoc] using hl i j
  · simpa only [Category.assoc] using hr i j
end Q473Plus.Cad
