import Cartier473Stalk

open AlgebraicGeometry CategoryTheory

namespace Cartier473

/-- Equations on the fixed atlas suffice, even when the output germ is
computed on a different affine neighbourhood of the point. -/
theorem family_germs_of_cover {X : Scheme.{0}} {ι : Type*}
    (I H : X.IdealSheafData) (U : ι → X.affineOpens)
    (cover : ∀ x : X, ∃ j, x ∈ (U j).1) (n : ℕ)
    (eqs : ∀ j, (I.ideal (U j)) ^ n = H.ideal (U j))
    (x : X) (V : X.affineOpens) (hx : x ∈ V.1) :
    (Ideal.map (X.presheaf.germ V.1 x hx).hom (I.ideal V)) ^ n =
      Ideal.map (X.presheaf.germ V.1 x hx).hom (H.ideal V) := by
  obtain ⟨j, hj⟩ := cover x
  rw [I.cartier473_germ_eq (U := V) (V := U j) hx hj,
      H.cartier473_germ_eq (U := V) (V := U j) hx hj,
      ← Ideal.map_pow, eqs j]

theorem family_germs_hyperplane {X : Scheme.{0}} {ι : Type*}
    (I : X.IdealSheafData) (U : ι → X.affineOpens)
    (cover : ∀ x : X, ∃ j, x ∈ (U j).1) (N : ℕ)
    (s : ∀ j, Γ(X, (U j).1))
    (eqs : ∀ j, (I.ideal (U j)) ^ (2 * N) = Ideal.span {s j})
    (x : X) (V : X.affineOpens) (hx : x ∈ V.1) :
    ∃ j, ∃ hj : x ∈ (U j).1,
      (Ideal.map (X.presheaf.germ V.1 x hx).hom (I.ideal V)) ^ (2 * N) =
        Ideal.span {(X.presheaf.germ (U j).1 x hj).hom (s j)} := by
  obtain ⟨j, hj⟩ := cover x
  refine ⟨j, hj, ?_⟩
  rw [I.cartier473_germ_eq (U := V) (V := U j) hx hj,
      ← Ideal.map_pow, eqs j, Ideal.map_span, Set.image_singleton]

end Cartier473
