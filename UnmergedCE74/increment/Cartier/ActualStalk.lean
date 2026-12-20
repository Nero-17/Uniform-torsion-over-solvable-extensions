import Cartier473Stalk

open AlgebraicGeometry CategoryTheory

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem actualStalkExt {X : Scheme.{0}} (I J : X.IdealSheafData)
    (test : ∀ x : X, ∃ U : X.affineOpens, ∃ hx : x ∈ U.1,
      Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U) =
      Ideal.map (X.presheaf.germ U.1 x hx).hom (J.ideal U)) :
    I = J := by
  have h (V : X.affineOpens) : I.ideal V = J.ideal V := by
    apply V.property.ideal_ext_iff.mpr
    intro x hx
    obtain ⟨U, hu, e⟩ := test x
    exact (I.cartier473_germ_eq (U := V) (V := U) hx hu).trans
      (e.trans (J.cartier473_germ_eq (U := U) (V := V) hu hx))
  exact le_antisymm (fun V => (h V).le) (fun V => (h V).ge)

set_option backward.isDefEq.respectTransparency false in
theorem actualPowerExt {X : Scheme.{0}} (I H : X.IdealSheafData) (n : ℕ)
    (test : ∀ x : X, ∃ U : X.affineOpens, ∃ hx : x ∈ U.1,
      (Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U)) ^ n =
      Ideal.map (X.presheaf.germ U.1 x hx).hom (H.ideal U)) :
    I ^ n = H := by
  apply actualStalkExt
  intro x
  obtain ⟨U, hx, e⟩ := test x
  refine ⟨U, hx, ?_⟩
  rw [← Ideal.map_pow] at e
  exact e

end Cartier473
