import Kummer473IndicatorGlue2548
open Polynomial

open AlgebraicGeometry CategoryTheory Opposite
open scoped Classical
namespace Q473.Kummer473

theorem indicatorGlueAtBranch2548 {X P : Scheme.{0}} (i : X ⟶ P)
    {U V W : P.affineOpens} (hu : W ≤ U) (hv : W ≤ V)
    {R S : Type} [CommRing R] [CommRing S]
    (q : R →+* P.presheaf.obj (op U.1)) (r : S →+* P.presheaf.obj (op V.1))
    (x E : R) (y F : S) {ι : Type} (marked : ι → Prop) (j l : ι)
    (hE : Ideal.Quotient.mk (Ideal.span {x}) E = if marked j then 1 else 0)
    (hF : Ideal.Quotient.mk (Ideal.span {y}) F = if marked l then 1 else 0)
    (hx : Ideal.map q (Ideal.span {x}) = i.ker.ideal U)
    (hy : Ideal.map r (Ideal.span {y}) = i.ker.ideal V)
    {T : Type} (C : ι → Set T)
    {A : Type} [CommRing A] [IsDomain A]
    (M : T → Submonoid A[X]) (hm : ∀ z, ∀ m : M z, constantCoeff (m : A[X]) ≠ 0)
    (B : T → Type) [∀ z, CommRing (B z)] [∀ z, IsDomain (B z)]
    [∀ z, Algebra A[X] (B z)] [∀ z, IsLocalization (M z) (B z)]
    (D : ∀ z, Subring (B z)) {κ : Type} (σ : ∀ z, κ → B z ≃+* B z)
    (hD : ∀ z, ∀ b : B z, b ∈ D z ↔ ∀ i, σ z i b = b)
    (a : ∀ z, D z) (e : T → ℕ) (he : ∀ z, 0 < e z)
    (ha : ∀ z, (a z : B z) = (algebraMap A[X] (B z) X)^(e z))
    (branch : ∀ z, {i // z ∈ C i} → Ideal (D z))
    (hinj : ∀ z, Function.Injective (branch z))
    (hmin : ∀ z i, (branch z i).IsPrime ∧ a z ∈ branch z i ∧
      ∀ J : Ideal (D z), J.IsPrime → a z ∈ J → J ≤ branch z i → branch z i ≤ J)
    (hit : i.ker.ideal W ≠ ⊤ → ∃ z, z ∈ C j ∧ z ∈ C l) (n : ℕ) :
    Ideal.map ((P.presheaf.map (homOfLE (show W.1 ≤ U.1 from hu)).op).hom.comp q)
      ((Ideal.span {x} ⊔ Ideal.span {1 - E}) ^ n) =
    Ideal.map ((P.presheaf.map (homOfLE (show W.1 ≤ V.1 from hv)).op).hom.comp r)
      ((Ideal.span {y} ⊔ Ideal.span {1 - F}) ^ n) := by
  refine indicatorGlue2548 i hu hv q r x E y F (marked j) (marked l) hE hF hx hy ?_ n
  intro hn
  obtain ⟨z, hj, hl⟩ := hit hn
  have huq := (localizedCoordinateMinimal473 (M z) (hm z) (D z) (σ z)
    (hD z) (a z) (e z) (he z) (ha z)).2
  have hjl : j = l := congrArg Subtype.val
    (hinj z (huq.unique (hmin z ⟨j, hj⟩) (hmin z ⟨l, hl⟩)))
  rw [hjl]

end Q473.Kummer473
