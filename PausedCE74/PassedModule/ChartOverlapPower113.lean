import ImageNat76
open AlgebraicGeometry CategoryTheory Opposite
namespace Cartier473
variable {X P : Scheme} (i : X ⟶ P)
    {U V W : P.affineOpens} (hu : W ≤ U) (hv : W ≤ V)
    {R T : Type*} [CommRing R] [CommRing T]
    (q : R →+* P.presheaf.obj (op U.1)) (J : Ideal R)
    (r : T →+* P.presheaf.obj (op V.1)) (K : Ideal T)
    (eqJ : Ideal.map q J = i.ker.ideal U)
    (eqK : Ideal.map r K = i.ker.ideal V)

include eqJ eqK in
theorem chartOverlapPower113 (n : ℕ) :
    Ideal.map ((P.presheaf.map (homOfLE (show W.1 ≤ U.1 from hu)).op).hom.comp q) (J ^ n) =
    Ideal.map ((P.presheaf.map (homOfLE (show W.1 ≤ V.1 from hv)).op).hom.comp r) (K ^ n) := by
  rw [Ideal.map_pow, Ideal.map_pow, imageNat76 i hu q J eqJ, imageNat76 i hv r K eqK]

include eqJ eqK in
theorem chartOverlapPull113 {Y : Scheme} (f : Y ⟶ P)
    (A : Y.Opens) (h : A ≤ f ⁻¹ᵁ W.1) (n : ℕ) :
    Ideal.map ((f.appLE W.1 A h).hom.comp
      ((P.presheaf.map (homOfLE (show W.1 ≤ U.1 from hu)).op).hom.comp q)) (J ^ n) =
    Ideal.map ((f.appLE W.1 A h).hom.comp
      ((P.presheaf.map (homOfLE (show W.1 ≤ V.1 from hv)).op).hom.comp r)) (K ^ n) := by
  simpa only [Ideal.map_map] using congrArg (Ideal.map (f.appLE W.1 A h).hom)
    (chartOverlapPower113 i hu hv q J r K eqJ eqK n)
end Cartier473
