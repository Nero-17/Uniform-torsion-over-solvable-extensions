import Kummer473IndicatorSpectrumAffine2548
open AlgebraicGeometry CategoryTheory Opposite
open scoped Classical
namespace Q473.Kummer473

theorem indicatorCommonMark2548 {X P : Scheme.{0}} (i : X ⟶ P)
    {U V W : P.affineOpens} (hu : W ≤ U) (hv : W ≤ V)
    {R S : Type} [CommRing R] [CommRing S]
    (q : R →+* P.presheaf.obj (op U.1)) (r : S →+* P.presheaf.obj (op V.1))
    (x E : R) (y F : S)
    (hE : E*E-E ∈ Ideal.span ({x} : Set R))
    (hF : F*F-F ∈ Ideal.span ({y} : Set S))
    (hx : Ideal.map q (Ideal.span {x}) = i.ker.ideal U)
    (hy : Ideal.map r (Ideal.span {y}) = i.ker.ideal V)
    (mark : Set (PrimeSpectrum (P.presheaf.obj (op W.1))))
    (left : ∀ Q : PrimeSpectrum (P.presheaf.obj (op W.1)), i.ker.ideal W ≤ Q.asIdeal →
      (((P.presheaf.map (homOfLE (show W.1 ≤ U.1 from hu)).op).hom.comp q) E ∉ Q.asIdeal ↔ Q ∈ mark))
    (right : ∀ Q : PrimeSpectrum (P.presheaf.obj (op W.1)), i.ker.ideal W ≤ Q.asIdeal →
      (((P.presheaf.map (homOfLE (show W.1 ≤ V.1 from hv)).op).hom.comp r) F ∉ Q.asIdeal ↔ Q ∈ mark))
    (n : ℕ) :
    Ideal.map ((P.presheaf.map (homOfLE (show W.1 ≤ U.1 from hu)).op).hom.comp q)
      ((Ideal.span {x} ⊔ Ideal.span {1 - E}) ^ n) =
    Ideal.map ((P.presheaf.map (homOfLE (show W.1 ≤ V.1 from hv)).op).hom.comp r)
      ((Ideal.span {y} ⊔ Ideal.span {1 - F}) ^ n) := by
  refine indicatorSpectrumAffine2548 i hu hv q r x E y F hE hF hx hy ?_ n
  intro J hJ
  let Q : PrimeSpectrum (P.presheaf.obj (op W.1)) :=
    ⟨J.comap (Ideal.Quotient.mk (i.ker.ideal W)), hJ.comap _⟩
  have hQ : i.ker.ideal W ≤ Q.asIdeal := by
    intro a ha
    change Ideal.Quotient.mk (i.ker.ideal W) a ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact J.zero_mem
  exact not_iff_not.mp ((left Q hQ).trans (right Q hQ).symm)

end Q473.Kummer473
