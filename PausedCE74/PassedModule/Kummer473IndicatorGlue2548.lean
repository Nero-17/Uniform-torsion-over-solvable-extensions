import Kummer473IndicatorAffine2548

open AlgebraicGeometry CategoryTheory Opposite
open scoped Classical
namespace Q473.Kummer473

theorem indicatorOnAffine2548 {X P : Scheme.{0}} (i : X ⟶ P)
    {U W : P.affineOpens} (hu : W ≤ U)
    {R : Type} [CommRing R] (q : R →+* P.presheaf.obj (op U.1))
    (x E : R) (mark : Prop)
    (hE : Ideal.Quotient.mk (Ideal.span {x}) E = if mark then 1 else 0)
    (hx : Ideal.map q (Ideal.span {x}) = i.ker.ideal U) :
    Ideal.map ((P.presheaf.map (homOfLE (show W.1 ≤ U.1 from hu)).op).hom.comp q)
      (Ideal.span {x} ⊔ Ideal.span {1 - E}) =
      if mark then i.ker.ideal W else ⊤ := by
  rw [indicatorIdeal2548 x E mark hE]
  by_cases hm : mark
  · rw [if_pos hm, if_pos hm]
    exact Cartier473.imageNat76 i hu q (Ideal.span {x}) hx
  · rw [if_neg hm, if_neg hm, Ideal.map_top]

theorem indicatorGlue2548 {X P : Scheme.{0}} (i : X ⟶ P)
    {U V W : P.affineOpens} (hu : W ≤ U) (hv : W ≤ V)
    {R S : Type} [CommRing R] [CommRing S]
    (q : R →+* P.presheaf.obj (op U.1)) (r : S →+* P.presheaf.obj (op V.1))
    (x E : R) (y F : S) (m k : Prop)
    (hE : Ideal.Quotient.mk (Ideal.span {x}) E = if m then 1 else 0)
    (hF : Ideal.Quotient.mk (Ideal.span {y}) F = if k then 1 else 0)
    (hx : Ideal.map q (Ideal.span {x}) = i.ker.ideal U)
    (hy : Ideal.map r (Ideal.span {y}) = i.ker.ideal V)
    (same : i.ker.ideal W ≠ ⊤ → (m ↔ k)) (n : ℕ) :
    Ideal.map ((P.presheaf.map (homOfLE (show W.1 ≤ U.1 from hu)).op).hom.comp q)
      ((Ideal.span {x} ⊔ Ideal.span {1 - E}) ^ n) =
    Ideal.map ((P.presheaf.map (homOfLE (show W.1 ≤ V.1 from hv)).op).hom.comp r)
      ((Ideal.span {y} ⊔ Ideal.span {1 - F}) ^ n) := by
  rw [Ideal.map_pow, Ideal.map_pow, indicatorOnAffine2548 i hu q x E m hE hx,
    indicatorOnAffine2548 i hv r y F k hF hy]
  by_cases h : i.ker.ideal W = ⊤
  · simp [h]
  · rw [propext (same h)]

end Q473.Kummer473
