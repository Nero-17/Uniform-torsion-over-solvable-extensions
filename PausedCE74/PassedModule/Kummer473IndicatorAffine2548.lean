import Kummer473IndicatorRestriction2548
import ChartOverlapPower113
open AlgebraicGeometry CategoryTheory Opposite
open scoped Classical
namespace Q473.Kummer473

variable {X P : Scheme.{0}} (i : X ⟶ P)
    {U V W : P.affineOpens} (hu : W ≤ U) (hv : W ≤ V)
    {R S : Type} [CommRing R] [CommRing S]
    (q : R →+* P.presheaf.obj (op U.1)) (r : S →+* P.presheaf.obj (op V.1))
    (x E : R) (y F : S) (mark : Prop)
    (hE : Ideal.Quotient.mk (Ideal.span {x}) E = if mark then 1 else 0)
    (hF : Ideal.Quotient.mk (Ideal.span {y}) F = if mark then 1 else 0)
    (hx : Ideal.map q (Ideal.span {x}) = i.ker.ideal U)
    (hy : Ideal.map r (Ideal.span {y}) = i.ker.ideal V)

include hE hF hx hy in
theorem indicatorAffineOverlap2548 (n : ℕ) :
    Ideal.map ((P.presheaf.map (homOfLE (show W.1 ≤ U.1 from hu)).op).hom.comp q)
      ((Ideal.span {x} ⊔ Ideal.span {1 - E}) ^ n) =
    Ideal.map ((P.presheaf.map (homOfLE (show W.1 ≤ V.1 from hv)).op).hom.comp r)
      ((Ideal.span {y} ⊔ Ideal.span {1 - F}) ^ n) := by
  refine indicatorOverlap2548 _ _ x E y F mark hE hF ?_ n
  have h := Cartier473.chartOverlapPower113 i hu hv q (Ideal.span {x}) r
    (Ideal.span {y}) hx hy 1
  simpa only [pow_one, Ideal.map_span, Set.image_singleton] using h

include hE hF hx hy in
theorem indicatorAffinePull2548 {Y : Scheme.{0}} (f : Y ⟶ P)
    (A : Y.Opens) (h : A ≤ f ⁻¹ᵁ W.1) (n : ℕ) :
    Ideal.map ((f.appLE W.1 A h).hom.comp
      ((P.presheaf.map (homOfLE (show W.1 ≤ U.1 from hu)).op).hom.comp q))
      ((Ideal.span {x} ⊔ Ideal.span {1 - E}) ^ n) =
    Ideal.map ((f.appLE W.1 A h).hom.comp
      ((P.presheaf.map (homOfLE (show W.1 ≤ V.1 from hv)).op).hom.comp r))
      ((Ideal.span {y} ⊔ Ideal.span {1 - F}) ^ n) := by
  simpa only [Ideal.map_map] using congrArg (Ideal.map (f.appLE W.1 A h).hom)
    (indicatorAffineOverlap2548 i hu hv q r x E y F mark hE hF hx hy n)

end Q473.Kummer473
