import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem affine_pullback94 {W X Y Z : Scheme.{0}}
    [IsAffine W] [IsAffine X] [IsAffine Y] [IsAffine Z]
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : IsPullback a b f g) :
    IsPushout f.appTop g.appTop a.appTop b.appTop := by
  have h : IsPullback (Spec.map a.appTop) (Spec.map b.appTop)
      (Spec.map f.appTop) (Spec.map g.appTop) := by
    refine sq.of_iso (asIso W.toSpecΓ) (asIso X.toSpecΓ)
      (asIso Y.toSpecΓ) (asIso Z.toSpecΓ) ?_ ?_ ?_ ?_
    · exact Scheme.toSpecΓ_naturality a
    · exact Scheme.toSpecΓ_naturality b
    · exact Scheme.toSpecΓ_naturality f
    · exact Scheme.toSpecΓ_naturality g
  apply IsPullback.op_iff.mp
  apply IsPullback.of_map_of_faithful Scheme.Spec
  exact h.flip

theorem affine_product94 (S V : Scheme.{0}) [IsAffine S] [IsAffine V] :
    IsPushout (terminal.from S).appTop (terminal.from V).appTop
      (prod.fst : S ⨯ V ⟶ S).appTop (prod.snd : S ⨯ V ⟶ V).appTop := by
  letI : IsAffineHom (prod.snd : S ⨯ V ⟶ V) := by
    have h := IsPullback.of_hasBinaryProduct' S V
    first
    | exact MorphismProperty.of_isPullback h (inferInstance : IsAffineHom (terminal.from S))
    | exact MorphismProperty.of_isPullback h.flip (inferInstance : IsAffineHom (terminal.from S))
  letI : IsAffine (S ⨯ V) := isAffine_of_isAffineHom (prod.snd : S ⨯ V ⟶ V)
  apply affine_pullback94
  exact IsPullback.of_hasBinaryProduct' S V

end Cartier473
