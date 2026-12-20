import Cartier473Join
import Cartier473Regular
import Cartier473Smooth

open AlgebraicGeometry CategoryTheory

namespace Cartier473

theorem hyperplane_power_cartier {X Y : Scheme.{0}} (f : X ⟶ Y)
    [Smooth f] [AlgebraicGeometry.IsIntegral Y]
    (I H : X.IdealSheafData) (N : ℕ) (hN : 0 < N) (heq : I ^ (2 * N) = H)
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X))
    (charts : ∀ p : X, ∃ U : X.affineOpens, p ∈ U.1 ∧
      ∃ s : Γ(X, U.1), H.ideal U = Ideal.span {s})
    (p : X) (V : X.affineOpens) (hp : p ∈ V.1) :
    ∃ a : X.presheaf.stalk p,
      Ideal.map (X.presheaf.germ V.1 p hp).hom (I.ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : X.presheaf.stalk p => a * t) := by
  haveI : AlgebraicGeometry.IsReduced X := reduced_of_smooth f
  exact cartier_on_charts X I H N hN heq avoids charts
    (germ_mul_injective_of_dense_units X) p V hp

end Cartier473
