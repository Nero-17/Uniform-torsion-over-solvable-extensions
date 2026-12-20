import FamilyGerms
import FamilyStalk
import Cartier473Hyperplane

open AlgebraicGeometry CategoryTheory

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem realStalkCartier {X Y : Scheme.{0}} (f : X ⟶ Y)
    [Smooth f] [AlgebraicGeometry.IsIntegral Y] {ι : Type*}
    (I H : X.IdealSheafData) (U : ι → X.affineOpens)
    (cover : ∀ x : X, ∃ j, x ∈ (U j).1) (N : ℕ) (hn : 0 < N)
    (eqs : ∀ j, (I.ideal (U j)) ^ (2 * N) = H.ideal (U j))
    (principal : ∀ j, ∃ s : Γ(X, (U j).1), H.ideal (U j) = Ideal.span {s})
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X))
    (p : X) (V : X.affineOpens) (hp : p ∈ V.1) :
    ∃ a : X.presheaf.stalk p,
      Ideal.map (X.presheaf.germ V.1 p hp).hom (I.ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : X.presheaf.stalk p => a * t) := by
  haveI : AlgebraicGeometry.IsReduced X := reduced_of_smooth f
  obtain ⟨j, hj⟩ := cover p
  obtain ⟨s, hs⟩ := principal j
  apply Q473Plus.Effect.Payload.HilbertGroup.cartier_of_power_local _
    (2 * N) (by omega) (X.presheaf.germ (U j).1 p hj s)
  · exact germ_mul_injective_of_dense_units X (U j).1 s _
      (dense_off_support X H avoids) (unit_off_support X H (U j) s hs) p hj
  · rw [family_germs_of_cover I H U cover (2 * N) eqs p V hp,
        H.cartier473_germ_eq (U := V) (V := U j) hp hj,
        hs, Ideal.map_span, Set.image_singleton]

end Cartier473
