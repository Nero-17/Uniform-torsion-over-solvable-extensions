import Kummer473OriginalDivisorGlue2548
import Kummer473IndicatorRestriction2548
open AlgebraicGeometry CategoryTheory Opposite
open scoped Classical
namespace Q473.Kummer473

theorem originalDivisorPull97 {X P : Scheme.{0}} (i : X ⟶ P)
    {U V W : P.affineOpens} (hu : W ≤ U) (hv : W ≤ V)
    {R S : Type} [CommRing R] [CommRing S]
    (q : R →+* P.presheaf.obj (op U.1)) (r : S →+* P.presheaf.obj (op V.1))
    (x E : R) (y F : S)
    (m l : Prop)
    (hE : Ideal.Quotient.mk (Ideal.span {x}) E = if m then 1 else 0)
    (hF : Ideal.Quotient.mk (Ideal.span {y}) F = if l then 1 else 0)
    (hx : Ideal.map q (Ideal.span {x}) = i.ker.ideal U)
    (hy : Ideal.map r (Ideal.span {y}) = i.ker.ideal V)
    (J : Ideal (P.presheaf.obj (op W.1)))
    (mark : ∀ Q : PrimeSpectrum (P.presheaf.obj (op W.1)), i.ker.ideal W ≤ Q.asIdeal →
      (m ↔ J ≤ Q.asIdeal) ∧ (l ↔ J ≤ Q.asIdeal))
    {Y : Scheme.{0}} (f : Y ⟶ P) (A : Y.Opens) (h : A ≤ f ⁻¹ᵁ W.1) (n : ℕ) :
    Ideal.map ((f.appLE W.1 A h).hom.comp
      ((P.presheaf.map (homOfLE (show W.1 ≤ U.1 from hu)).op).hom.comp q))
      ((Ideal.span {x} ⊔ Ideal.span {1-E}) ^ n) =
    Ideal.map ((f.appLE W.1 A h).hom.comp
      ((P.presheaf.map (homOfLE (show W.1 ≤ V.1 from hv)).op).hom.comp r))
      ((Ideal.span {y} ⊔ Ideal.span {1-F}) ^ n) := by
  have idem : ∀ {D : Type} [CommRing D] (a b : D) (p : Prop),
      Ideal.Quotient.mk (Ideal.span {a}) b = (if p then 1 else 0) →
      b*b-b ∈ Ideal.span ({a} : Set D) := by
    intro D inst a b p hb
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_mul, hb]
    split <;> simp
  conv_lhs => rw [← Ideal.map_map]
  conv_rhs => rw [← Ideal.map_map]
  apply congrArg (Ideal.map (f.appLE W.1 A h).hom)
  refine originalDivisorGlue2548 i hu hv q r x E y F (idem x E m hE) (idem y F l hF)
    hx hy J ?_ ?_ n
  · intro Q hQ
    rw [indicatorIdeal2548 x E m hE]
    refine Iff.trans ?_ (mark Q hQ).1
    split_ifs with hmark
    · rw [Cartier473.imageNat76 i hu q (Ideal.span {x}) hx]
      exact iff_of_true hQ hmark
    · rw [Ideal.map_top]
      exact iff_of_false (fun ht => Q.isPrime.ne_top (top_unique ht)) hmark
  · intro Q hQ
    rw [indicatorIdeal2548 y F l hF]
    refine Iff.trans ?_ (mark Q hQ).2
    split_ifs with hmark
    · rw [Cartier473.imageNat76 i hv r (Ideal.span {y}) hy]
      exact iff_of_true hQ hmark
    · rw [Ideal.map_top]
      exact iff_of_false (fun ht => Q.isPrime.ne_top (top_unique ht)) hmark

end Q473.Kummer473
