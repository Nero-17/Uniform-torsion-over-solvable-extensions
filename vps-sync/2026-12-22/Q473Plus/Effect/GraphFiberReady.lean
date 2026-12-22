import Q473Plus.Effect.SmoothGraphIso

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q473Plus.Effect.Payload

noncomputable def graphFiberSections {X Y T : Scheme.{0}} (f : X ⟶ Y) (y : T ⟶ Y) :
    {u : T ⟶ X // u ≫ f = y} ≃
      {s : T ⟶ pullback f y // s ≫ pullback.snd f y = 𝟙 T} where
  toFun u := ⟨pullback.lift u.val (𝟙 T) (u.property.trans (Category.id_comp y).symm),
    pullback.lift_snd _ _ _⟩
  invFun s := ⟨s.val ≫ pullback.fst f y, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, s.property, Category.id_comp]⟩
  left_inv u := by
    apply Subtype.ext
    exact pullback.lift_fst _ _ _
  right_inv s := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans s.property.symm

end Q473Plus.Effect.Payload

