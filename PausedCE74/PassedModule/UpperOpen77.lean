import UpperNat76
import Join09

open AlgebraicGeometry CategoryTheory
namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem upperOpen77 {D X P : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i] (U : P.affineOpens)
    (H : P.IdealSheafData) (N r : ℕ)
    (hu : (Ideal.map (i.app U.1).hom ((d ≫ i).ker.ideal U)) ^ (2 * N) ≤
      Ideal.map (i.app U.1).hom (H.ideal U)) :
    ((d ≫ i).ker.ideal U) ^ (2 * N * r) ⊔ RingHom.ker (i.app U.1).hom ≤
      (H.ideal U) ^ r ⊔ RingHom.ker (i.app U.1).hom :=
  upperNat76 (i.app U.1).hom (i.app_surjective U.1 U.2)
    ((d ≫ i).ker.ideal U) (H.ideal U) N hu r

end Cartier473
