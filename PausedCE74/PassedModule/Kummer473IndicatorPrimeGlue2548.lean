import Kummer473IndicatorGlue2548

open AlgebraicGeometry CategoryTheory Opposite
open scoped Classical
namespace Q473.Kummer473

theorem indicatorGlueAtPrime2548 {X P : Scheme.{0}} (i : X ⟶ P)
    {U V W : P.affineOpens} (hu : W ≤ U) (hv : W ≤ V)
    {R S : Type} [CommRing R] [CommRing S]
    (q : R →+* P.presheaf.obj (op U.1)) (r : S →+* P.presheaf.obj (op V.1))
    (x E : R) (y F : S) (marked : Ideal (P.presheaf.obj (op W.1)) → Prop) (m k : Prop)
    (hE : Ideal.Quotient.mk (Ideal.span {x}) E = if m then 1 else 0)
    (hF : Ideal.Quotient.mk (Ideal.span {y}) F = if k then 1 else 0)
    (hx : Ideal.map q (Ideal.span {x}) = i.ker.ideal U)
    (hy : Ideal.map r (Ideal.span {y}) = i.ker.ideal V)
    (left : ∀ J : Ideal (P.presheaf.obj (op W.1)), J.IsPrime →
      i.ker.ideal W ≤ J → (m ↔ marked J))
    (right : ∀ J : Ideal (P.presheaf.obj (op W.1)), J.IsPrime →
      i.ker.ideal W ≤ J → (k ↔ marked J)) (n : ℕ) :
    Ideal.map ((P.presheaf.map (homOfLE (show W.1 ≤ U.1 from hu)).op).hom.comp q)
      ((Ideal.span {x} ⊔ Ideal.span {1 - E}) ^ n) =
    Ideal.map ((P.presheaf.map (homOfLE (show W.1 ≤ V.1 from hv)).op).hom.comp r)
      ((Ideal.span {y} ⊔ Ideal.span {1 - F}) ^ n) := by
  refine indicatorGlue2548 i hu hv q r x E y F m k hE hF hx hy ?_ n
  intro hn
  obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal (i.ker.ideal W) hn
  exact (left J hJ.isPrime hle).trans (right J hJ.isPrime hle).symm

end Q473.Kummer473
