import FamilyGerms
import Cartier473Final

open AlgebraicGeometry CategoryTheory

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem family_germs_regular_hyperplane {X Y : Scheme.{0}} {ι : Type*}
    (f : X ⟶ Y) [Smooth f] [AlgebraicGeometry.IsIntegral Y]
    (I H : X.IdealSheafData) (U : ι → X.affineOpens)
    (cover : ∀ x : X, ∃ j, x ∈ (U j).1) (N : ℕ)
    (s : ∀ j, Γ(X, (U j).1))
    (power : ∀ j, (I.ideal (U j)) ^ (2 * N) = H.ideal (U j))
    (eqs : ∀ j, H.ideal (U j) = Ideal.span {s j})
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X))
    (x : X) (V : X.affineOpens) (hx : x ∈ V.1) :
    ∃ j, ∃ hj : x ∈ (U j).1,
      (Ideal.map (X.presheaf.germ V.1 x hx).hom (I.ideal V)) ^ (2 * N) =
        Ideal.span {(X.presheaf.germ (U j).1 x hj).hom (s j)} ∧
      Function.Injective (fun t : X.presheaf.stalk x =>
        (X.presheaf.germ (U j).1 x hj).hom (s j) * t) := by
  haveI : AlgebraicGeometry.IsReduced X := reduced_of_smooth f
  obtain ⟨j, hj, he⟩ := family_germs_hyperplane I U cover N s
    (fun k => (power k).trans (eqs k)) x V hx
  refine ⟨j, hj, he, ?_⟩
  exact germ_mul_injective_of_dense_units X (U j).1 (s j) _
    (dense_off_support X H avoids)
    (unit_off_support X H (U j) (s j) (eqs j)) x hj

end Cartier473
