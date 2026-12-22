import Q473Plus.Effect.ClosedFactor

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry

theorem closed_range_iso {X Y Z : Scheme.{0}} [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.IsReduced Y] (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsClosedImmersion f] [IsClosedImmersion g] (h : Set.range f = Set.range g) :
    ∃ a : X ≅ Y, a.hom ≫ g = f := by
  obtain ⟨a,ha⟩ := closed_factor f g h.le
  obtain ⟨b,hb⟩ := closed_factor g f h.ge
  have ab : a ≫ b = 𝟙 X := by
    apply (cancel_mono f).mp
    rw [Category.assoc,hb,ha,Category.id_comp]
  have ba : b ≫ a = 𝟙 Y := by
    apply (cancel_mono g).mp
    rw [Category.assoc,ha,hb,Category.id_comp]
  exact ⟨⟨a,b,ab,ba⟩,ha⟩

end Q473Plus.Effect.Payload
