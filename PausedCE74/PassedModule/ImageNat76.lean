import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

open AlgebraicGeometry CategoryTheory Opposite

namespace Cartier473

theorem imageNat76 {X P : Scheme} (i : X ⟶ P)
    {U V : P.affineOpens} (h : V ≤ U)
    {R : Type*} [CommRing R]
    (q : R →+* P.presheaf.obj (op U.1)) (J : Ideal R)
    (eqJ : Ideal.map q J = i.ker.ideal U) :
    Ideal.map ((P.presheaf.map (homOfLE (show V.1 ≤ U.1 from h)).op).hom.comp q) J =
      i.ker.ideal V := by
  rw [← Ideal.map_map, eqJ]
  exact i.ker.map_ideal h

end Cartier473
